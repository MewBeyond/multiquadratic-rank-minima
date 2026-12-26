"""Build the Lean sources once each and check the dependencies of every theorem.

Run inside the pinned Lake environment or with the pinned dependency oleans on LEAN_PATH.
The project itself is recompiled in a fresh temporary directory.
"""
from __future__ import annotations
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT/'lean'
ALLOWED = frozenset(('propext','Classical.choice','Quot.sound'))
ORDER = ('Planes Local Separation Cover Rigidity Selection Fibres Markers Tower Points '
         'Extrema Families Coordinates Colour Twins Spectrum Leading Frobenius Quadratic Classifier Labels Counting Sieve Synthesis Threshold Example Concrete Inert Mass Central Theta Witness Halves').split()
NAMES = ['Minima.'+n for n in ORDER]+['Minima','Audit']


def source(name):
    return LEAN.joinpath(*name.split('.')).with_suffix('.lean')


def declarations():
    names = []
    for module in NAMES[:-1]:
        ns = []
        for line in source(module).read_text(encoding='utf-8').splitlines():
            if line.startswith('namespace '):
                ns.append(line.split()[1])
            elif line.startswith('end ') and ns and line.split()[1]==ns[-1]:
                ns.pop()
            m = re.match(r'(?:@\[[^\]]+\] )?theorem ([\w.]+)',line)
            if m:
                names.append('.'.join([*ns,m[1]]))
    if len(set(names))!=len(names):
        raise ValueError('Duplicate theorem name')
    return names


def expected_audit():
    return ('import Minima\n\n'
            '-- Direct dependency reports for all named theorems.\n'
            '\n'
            + ''.join('#print axioms '+n+'\n' for n in declarations()))


def verify_sources():
    modules = {f.stem for f in (LEAN/'Minima').glob('*.lean')}
    if set(ORDER)!=modules:
        raise ValueError('Update the module inventory')
    seen = set()
    for n in NAMES:
        src = source(n).read_text(encoding='utf-8')
        if re.search(r'\b(?:sorry|admit|axiom|unsafe|implemented_by|native_decide|'
                     r'run_tac|evalExpr|ofReduceBool|sorryAx)\b',src):
            raise ValueError('Unexpected declaration or proof term in '+n)
        for dep in re.findall(r'^import (Minima[\w.]*)$',src,re.M):
            if dep not in seen:
                raise ValueError('Bad build order at '+dep)
        seen.add(n)
    if source('Audit').read_text(encoding='utf-8')!=expected_audit():
        raise ValueError('Stale dependency audit')


def bundle():
    """Use separate sections to keep each module's local options scoped."""
    imports, groups = [], []
    for n in NAMES:
        body = []
        for line in source(n).read_text(encoding='utf-8').splitlines():
            if line.startswith('import '):
                if not line.startswith('import Minima') and line not in imports:
                    imports.append(line)
            else:
                body.append(line)
        scope = 'File'+n.replace('.','')
        groups.extend(['section '+scope,*body,'end '+scope])
    return '\n'.join([*imports,*groups,''])


def windows_gate():
    if os.name!='nt':
        return
    cmd = ("$ErrorActionPreference='Stop'; "
           "$n=@(Get-Process -Name lean -ErrorAction SilentlyContinue).Count; "
           "$k=(Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory; "
           "Write-Output $n; Write-Output $k")
    n,k = map(int,subprocess.check_output(
        ['powershell.exe','-NoProfile','-NonInteractive','-Command',cmd],
        text=True).split())
    if n>=3 or k<5*1024*1024:
        raise SystemExit('Lean build deferred by host resource gate.')


def run_lean(args,cwd,env):
    windows_gate()
    p=subprocess.run(['lean',*args],cwd=cwd,env=env,stdout=subprocess.PIPE,
                     stderr=subprocess.STDOUT,encoding='utf-8',errors='replace')
    if p.returncode:
        print(p.stdout)
        raise SystemExit(p.returncode)
    return p.stdout


def inspect_reports(log):
    rows = re.findall(r"'([^']+)' (?:does not depend on any axioms|"
                      r"depends on axioms:\s*\[([^\]]*)\])",log)
    if Counter(n for n,_ in rows)!=Counter(declarations()):
        raise ValueError('Missing or extra Lean dependency report')
    deps = set()
    for name,group in rows:
        axioms = {s.strip() for s in group.split(',') if s.strip()}
        if axioms - ALLOWED:
            raise ValueError(name+' uses unexpected dependencies '+str(axioms-ALLOWED))
        deps.update(axioms)
    return dict(theorems=len(rows),dependencies=sorted(deps))


def replay(single=False):
    verify_sources()
    env=dict(os.environ, LEAN_NUM_THREADS='1')
    version=run_lean(['--version'],LEAN,env)
    if not re.search(r'\bversion 4\.24\.0\b',version):
        raise ValueError('Lean 4.24.0 required')
    flags=['-j1','--trust=0','-DwarningAsError=true']
    build=LEAN/'.lake'
    build.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=build) as scratch:
        tmp=Path(scratch).resolve()
        env['LEAN_PATH']=os.pathsep.join(p for p in [str(tmp),str(LEAN),env.get('LEAN_PATH')] if p)
        if single:
            file=tmp/'Combined.lean'
            file.write_text(bundle(),encoding='utf-8')
            log=run_lean([*flags,'--root='+str(tmp),str(file)],LEAN,env)
        else:
            log=''
            for n in NAMES:
                out=tmp.joinpath(*n.split('.')).with_suffix('.olean')
                out.parent.mkdir(exist_ok=True,parents=True)
                log+=run_lean([*flags,'-o',str(out),str(source(n).relative_to(LEAN))],LEAN,env)
                print('Checked',n,flush=True)
    return dict(lean='4.24.0',mode='combined' if single else 'modules',**inspect_reports(log))


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--combined',action='store_true',help='Load common dependencies once')
    args=parser.parse_args()
    print(json.dumps(replay(args.combined),indent=2))
