"""Isogenous pairs in Theorem J. The rank intervals below are checks only."""
from math import gcd
import json
from cypari import pari
from check import require, prime, squarefree, legendre
from pari_checks import disc, loc_table, bits


def squarefree_part(m):
    require(m!=0,'zero is not a square class')
    t=abs(m)
    p=2
    while p*p<=t:
        while t%(p*p)==0:
            t//=p*p
        p+=1
    return t if m>0 else -t


def odd_factors(n):
    x=abs(n)
    p=3
    while x%2==0:
        x//=2
    while p*p<=x:
        if x%p==0:
            yield p
            while x%p==0:
                x//=p
        p+=2
    if x>1:
        yield x


def prepare(t):
    b=t*t-64
    require(t>=37 and t%4==1 and prime(t) and (t-1)**2<b<t*t,('parameter',t))
    a=(b-1)//4
    pari(f'E=ellinit([0,{b},0,{-16*b},0]);'
         f'Q=ellinit([1,{a},0,{-b},0]);'
         f'J=ellinit([0,{-2*b},0,{b*t*t},0]);')
    require(int(pari('Q.disc'))==b**3*t*t,'good dyadic model')
    require(int(pari('E.j==Q.j && E.j!=J.j'))==1,'j comparison')
    require(int(pari('E.j')*t**2)==(t*t-16)**3,'j numerator')
    require(int(pari('denominator(E.j)'))==t*t,'j denominator')
    require(b*b+64*b==b*t*t and 4*b*b-4*b*t*t==-256*b,'two-torsion')
    N=int(pari('ellglobalred(E)[1]'))
    require(N==int(pari('ellglobalred(J)[1]')) and N%2==1,'conductor')
    return b,N


def rank_interval(name,d):
    h=disc(squarefree_part(d))
    pari('setrand(37);')
    r=pari(f'ellrank(elltwist({name},{h}),0)')
    return int(r[0]),int(r[1])


def witnesses():
    # K=Q(sqrt(a)). The losing curve is J for a>0 and E for a<0.
    # Its two-torsion field is Q(sqrt(-a)).
    cases=((37,145,7,11,0),(37,-145,43,47,3),
           (89,97,7,19,0),(89,-97,11,31,1))
    out=[]
    for t,a,p,q,r in cases:
        b,N=prepare(t)
        d=p*q
        require(abs(a)==squarefree_part(b),'field square class')
        require(gcd(d,2*N*b)==1 and p!=q and prime(p) and prime(q),'prime pair')
        for v in (p,q):
            require(legendre(a,v)==-1 and legendre(-a,v)==1,'splitting')
            # Count the x-coordinates of nonidentity two-torsion in each model.
            for k,A,B in ((1,b,-16*b),(-1,-2*b,b*t*t)):
                roots=sum(x*(x*x+A*x+B)%v==0 for x in range(v))
                require(roots==(1 if k*a>0 else 3),'two-torsion over residue field')
        intervals={name:rank_interval(name,d) for name in ['E','J']}
        anti={name:rank_interval(name,d*a) for name in ['E','J']}
        for test,want in [(intervals,r),(anti,0)]:
            lo=max(h[0] for h in test.values())
            hi=min(h[1] for h in test.values())
            require(lo==hi==want,(t,d,test))
        out.append(dict(t=t,d=d,field=a,primes=[p,q],N=N,rank_intervals=intervals,
                        anti_intervals=anti))
    return out


def run():
    count=signs=places=0
    for t in range(37,242,4):
        if not prime(t):
            continue
        count+=1
        b,N=prepare(t)
        finite=[2,*odd_factors(b),t]
        for p in finite:
            table=loc_table(p)
            k=bits(-1,p)
            require(all(table[j]==table[j^k] for j in range(len(table))),
                    ('local -1 period',t,p,table))
            places+=1
        tests={k for k in range(1,62) if squarefree(k)}
        tests.update([t,*odd_factors(b),squarefree_part(b),t*squarefree_part(b)])
        for u in sorted(tests):
            D,D1=disc(u),disc(-u)
            row=[int(x) for x in pari(f'[ellrootno(elltwist(E,{D})),'
                    f'ellrootno(elltwist(E,{D1})),ellrootno(elltwist(J,{D})),'
                    f'ellrootno(elltwist(J,{D1}))]')]
            z=row[0]
            require(row==[z,-z,z,-z],('opposite signs',t,u,row))
            signs+=len(row)
    return dict(parameters=count,local_tables=places,global_twist_signs=signs,
                examples=witnesses())


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
