"""Independent dual-space and sharpness checks for Theorem L."""
from collections import Counter
from math import prod
import json
from cypari import pari
from check import prime, require, subspaces
from spectrum import dot
from pari_checks import disc


def dual():
    D=16
    planes=[frozenset(V) for V in subspaces(4)]
    perp={U:frozenset(x for x in range(D) if not any(dot(x,y) for y in U))
          for U in planes}
    direct=0
    for U in planes:
        require(perp[perp[U]]==U and len(perp[U])*len(U)==D,'perfect pairing')
        for W in planes:
            if U&W=={0}:
                require(len(perp[U]&perp[W])*len(U)==len(perp[W]),'quotient size')
                direct+=1
    # All supports of a union in the dual, including the origin.
    masks=[sum(1<<x for x in V) for V in sorted(planes,key=len,reverse=True)]
    levels=Counter()
    for blocked in range(1,1<<D,2):
        w=next(W for W in masks if W&blocked==1)
        d=D//w.bit_count()
        levels[d]+=1
        require(d<=blocked.bit_count(),'dual compression')
    # A fourth dyadic direction cannot coexist with a different index-eight kernel.
    # Every wrong candidate has a three-plane witnessing the parity obstruction.
    lines=[U for U in planes if len(U)==2]
    triples=[U for U in planes if len(U)==8]
    wrong=0
    for Y in lines:
        for K in lines:
            if Y!=K:
                require(any(Y<=W and W&K=={0} for W in triples),'dyadic restriction')
                wrong+=1
    return dict(direct_pairs=direct,unions=sum(levels.values()),sizes=dict(levels),
                dyadic_obstructions=wrong)


def sharp():
    ps=[31,47,79,127,191]
    require(all(prime(p) and p%16==15 for p in ps),'sharpness primes')
    words=1<<len(ps)
    def support(m):
        return [p for j,p in enumerate(ps) if m>>j&1]
    base=int(pari('ellrootno(ellinit([2,0]))'))
    anchor=2 if base>0 else 98
    cols={}
    for m in range(words):
        for mult in (1,-7):
            d=mult*prod(support(m))
            tag=int(pari(f'ellrootno(ellinit([{anchor*d*d},0]))')==-1)
            cols[m,tag]=d
    require(len(cols)==2*words,'every local pattern')
    checked=0
    for i in range(1,words):
        a=2*prod(-p for p in support(i))
        if int(pari(f'ellrootno(ellinit([{a},0]))'))==1:
            a*=49
        pari(f'E=ellinit([{a},0]);')
        for (m,t),d in cols.items():
            actual=int(pari(f'ellrootno(elltwist(E,{disc(d)}))'))
            require(actual==(-1)**(1+t+dot(i,m)),('row',i,m,t,actual))
            checked+=1
    minima=[]
    for k in range(1,len(ps)+1):
        size=min(len(V) for V in subspaces(k)
                 if all(any(dot(i,m) for m in V) for i in range(1,1<<k)))
        require(size==1<<k,'attainment')
        minima.append(size)
    return dict(rows=words-1,signs=checked,first_degrees=minima)


def run():
    return dict(dual=dual(),sharp=sharp())


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
