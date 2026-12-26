"""Verify the fifteen shared claim sentences and their links to Lean reports."""
from pathlib import Path
import argparse
import json
import re
import unicodedata
from replay import ROOT, declarations, verify_sources


def read(file):
    return (ROOT / file).read_text(encoding='utf-8')


def check(test, message):
    if not test:
        raise ValueError(message)


def normalized(s):
    t=unicodedata.normalize('NFKC',s)
    return re.sub(r'[\s\u00ad\u2010\-]+','',t)


def table():
    data=json.loads(read('audit/central.json'))
    keys=('d','N','sign','cutoff','lower','upper','tail')
    items=sorted(tuple(r[k] for k in keys) for r in data['rows'])
    src=read('lean/Minima/Central.lean')
    block=src.split('def rows : List Row := [')[1].split(']')[0]
    finite=sorted(tuple(map(int,t.split(','))) for t in re.findall(r'⟨([^⟩]+)⟩',block))
    check(data['scale']==2**88 and len(items)==len(set(items))==128,'Critical table size')
    check(finite==items,'Critical coefficients or endpoints')
    print('All 128 rows agree between JSON and Lean.')
    coords=json.loads(read('audit/points.json'))
    source=read('lean/Minima/Witness.lean').split('def table : List Entry := [')[1].split(']')[0]
    formal=[list(map(int,t.split(','))) for t in re.findall(r'⟨([^⟩]+)⟩',source)]
    tex=read('paper/witness.tex')
    values=dict(re.findall(r'\$(w_[12])=(\d+)\$',tex))
    entries=tex.split(r'\midrule')[1]
    for var,value in values.items():
        entries=entries.replace(var,value)
    points=[list(map(int,re.findall(r'\$(\d+)\$',line))) for line in entries.splitlines()
            if line.startswith('$')]
    check(len(coords)==16 and formal==coords and sorted(coords)==points,'Point records')
    check({r[0] for r in coords}=={r[0] for r in items if r[2]==-1},'Rank support')
    print('All 16 point records agree between JSON, Lean and TeX.')


def audit(pdf=False):
    verify_sources()
    table()
    claims=dict(re.findall(r'\\newcommand\{\\claim([A-O])\}\{([^{}]+)\}',read('paper/claims.tex')))
    check(list(claims)=='A B C D E F G H I J K L M N O'.split(),'Unexpected claim labels')
    abstract=read('paper/main.tex').split(r'\kicker{ABSTRACT}')[1].split(r'\thinrule')[0]
    article=read('paper/results.tex')+'\n'+read('paper/counting.tex')+'\n'+read('paper/colour.tex')+'\n'+read('paper/twins.tex')+'\n'+read('paper/spectrum.tex')+'\n'+read('paper/threshold.tex')+'\n'+read('paper/inert.tex')+'\n'+read('paper/asymptotic.tex')+'\n'+read('paper/central.tex')
    theorems=re.findall(r'\\begin\{mainthm\}(.*?)\\end\{mainthm\}',article,re.S)
    check(len(theorems)==len(claims),'Theorem count')
    lean=read('lean/Minima.lean')
    md=read('README.md')
    credit='由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成'
    check(md.count(credit)==1,'Credit line')
    verified=set(declarations())
    if pdf:
        import pymupdf
        doc=pymupdf.open(ROOT/'paper/main.pdf')
        pages=[normalized(p.get_text()) for p in doc]
        check(all(abs(p.rect.width-595.28)<0.1 and abs(p.rect.height-841.89)<0.1 for p in doc),'A4')
        check(normalized(credit.replace('**','')) in pages[0],'PDF credit')
    for (key,s),theorem in zip(claims.items(),theorems):
        cmd='\\claim'+key
        check(abstract.count(cmd)==1 and theorem.count(cmd)==1,key+' TeX')
        check(lean.count(key+'. '+s)==1 and md.count('**'+key+'.** '+s)==1,key+' text')
        ln=lean.split(key+'. '+s+'\n\n')[1].splitlines()[0]
        links=re.findall(r'`(Minima\.[\w.]+)`',ln)
        check(len(links)>0 and all(t in verified for t in links),key+' proof anchors')
        group=md.split('**'+key+'.** '+s+'\n\n')[1].splitlines()[0]
        check(links==['Minima.'+t for t in re.findall(r'`([\w.]+)`',group)],key+' proof index')
        if pdf:
            q=normalized(s)
            check(q in pages[0] and sum(q in p for p in pages[1:])==1,key+' PDF text')
        print(key,'OK',len(links),'named dependencies')
    print('All claim sentences and anchors agree.')


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--pdf',action='store_true',help='also extract the PDF with PyMuPDF')
    audit(p.parse_args().pdf)
