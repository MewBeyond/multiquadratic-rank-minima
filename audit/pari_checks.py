"""PARI cross-checks via cypari. These computations do not enter the proof."""
import json
from math import prod, isqrt
from cypari import pari
from check import ROOT, TWISTS, require, prime, trace, squarefree, legendre, negative


def disc(d):
    return d if d % 4 == 1 else 4*d


def unit(p):
    return next(k for k in range(2,p) if squarefree(k) and legendre(k,p)==-1)


def loc_table(p):
    basis = [-1,2,5] if p==2 else [unit(p),p]
    word = ''
    for i in range(1 << len(basis)):
        d = prod(v for j,v in enumerate(basis) if i>>j & 1)
        # Normalize the changed local root number by (d,-1)_p.
        value = int(pari(f'ellrootno(E,{p})*ellrootno(elltwist(E,{disc(d)}),{p})'
                         f'*hilbert({d},-1,{p})'))
        word += {1:'+',-1:'-'}[value]
    return word


def bits(d,p):
    v = int(d%p==0)
    u = d//(p**v)
    if p==2:
        return {1:0,7:1,5:4,3:5}[u%8] + 2*v
    return int(legendre(u,p)==-1)+2*v


def word_index(d,tables):
    n = int(d<0)
    jump = 2
    for p,tab in tables:
        n += jump*bits(d,p)
        jump *= len(tab)
    return n


def run():
    models = json.loads((ROOT/'audit'/'curves.json').read_text(encoding='ascii'))
    samples = [d for d in range(-256,257) if squarefree(d)]
    aps = 0
    checked = 0
    for m in models:
        a,N,tables = m['model'],m['N'],m['tables']
        pari('E=ellinit('+str(a)+');')
        require(int(pari('ellglobalred(E)[1]'))==N,m['label'])
        require(int(pari('ellrootno(E)'))==m['sign'],m['label'])
        require([p for p,_ in tables] == [i for i in range(2,2*N+1)
                    if 2*N%i==0 and prime(i)], 'bad places')
        require(all(loc_table(p)==t for p,t in tables),m['label'])
        res = pari('ellrank(E,0)')
        require(int(res[0])==int(res[1])==m['rank'], str(res)[:65])
        for j,p in enumerate(k for k in range(2,502) if prime(k)):
            ap = int(pari(f'ellap(E,{p})'))
            require(ap==trace(a,p) and ap*ap<=4*p, (a,p,ap))
            if p<=19:
                require(m['ap'][j]==ap,(m['label'],p))
            aps += 1
        for d in samples:
            s = negative(word_index(d,tables),[t for p,t in tables])
            expect = m['sign'] * (1 if s else -1)
            got = int(pari(f'ellrootno(elltwist(E,{disc(d)}))'))
            require(got==expect,(m['label'],d,got,expect))
            checked += 1
    extra = []
    for d in TWISTS:
        R=pari(f'T=ellinit([0,{15*d},0,{45*d*d},0]);'
               '[ellglobalred(T)[1],ellrootno(T),ellrank(T,0)]')
        require(int(R[1])==(-1 if d==1 else 1),d)
        require(int(R[2][0])==int(R[2][1])==int(d==1),d)
        extra.append((d,int(R[0]),int(R[1]),int(R[2][0]),int(R[2][1])))
    return dict(pari=str(pari('version()')),curves=len(models),prime_traces=aps,
                global_twist_signs=checked,descent_comparison=extra)


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
