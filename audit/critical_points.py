"""Verify the sixteen points by substitution or reproduce the two larger searches.

The optional searches are numerical ways to find candidates. The proof uses
only the integer identities and the fact that all the y coordinates are nonzero.
"""
from pathlib import Path
import argparse
import json
import math

from cypari import pari
from check import require
from labels import classes
from theta import EXPECTED, LAST, digest, fast

POINTS=Path(__file__).with_name('points.json')


def read():
    return json.loads(POINTS.read_text(encoding='ascii'))


def coordinates(row):
    d,t,u,v,w=row
    require(t in (1,5) and min(u,v,w)>0,('signs',d))
    require(t*w*w==-t*t*u**4+15*t*d*u*u*v*v-45*d*d*v**4,('quartic',d))
    x,y=-t*u*u,t*u*w
    require(y and y*y==x**3+15*d*x*x*v*v+45*d*d*x*v**4,('curve',d))
    return x,y,v


def run():
    records=read()
    ds=classes((-2,3,5,7,17,23,37))
    valid={d for d in ds if d>0 and d%8==1}
    require(len(records)==len(valid)==16 and {e[0] for e in records}==valid,'active characters')
    for e in records:
        d=e[0]
        x,y,v=coordinates(e)
        pair=pari(f'T=ellinit([0,{15*d},0,{45*d*d},0]);'
                  f'[ellisoncurve(T,[{x}/{v*v},{y}/{v**3}]),elltors(T)[1]]')
        require(list(map(int,pair))==[1,2],('point and torsion',d))
    return sorted(valid)


def representatives(N,D,beta):
    """One oriented form per reduced class. The order fixes the numerical recipe."""
    size=int(pari(f'qfbclassno({D})'))
    reps={}
    require((beta*beta-D)%(4*N)==0,'orientation')
    for k in range(1,2300):
        for j in range(k):
            b=beta+2*N*j
            c=(b*b-D)//(4*N)
            if c%k: continue
            key=str(pari(f'qfbred(Qfb({N*k},{b},{c//k}))'))
            reps.setdefault(key,(k,b))
        if len(reps)==size:
            return list(reps.values())
    raise ValueError('Incomplete list of quadratic forms')


def recover(d,library=None):
    if d==29785:
        h,N,D,beta,j,bound=-5,200,-17871,23,2,60
    elif d==43401:
        h,N,D,beta,j,bound=-37,273800,-391,56347,0,61
        require(library,'For 43401 supply the series library with --library')
    else:
        raise ValueError('Unknown search')
    pari.allocatemem(32000000,215000000,silent=True)
    pari.set_real_precision(182)
    reps=representatives(N,D,beta)
    print('Reduced classes',len(reps),'level',N,flush=True)
    pari(f'H=ellinit([0,{5*h},0,{5*h*h},0]);E=ellminimalmodel(H,&u);'
         'r=u[2];U=E.omega[1];V=E.omega[2];')
    require(int(pari('ellglobalred(E)[1]'))==N,'auxiliary conductor')
    if d==29785:
        def cutoff(k):
            return math.ceil(180*math.log(10)*N*k/(math.pi*math.sqrt(-D)))|1
        pari(f'A=ellan(E,{cutoff(max(k for k,b in reps))});ys=0;')
        for k,b in reps:
            pari(f'z=exp(-Pi*(sqrt({-D})+I*{b})/{N*k});z2=z*z;t=0;'
                 f'forstep(i={cutoff(k)},1,-2,t=t*z2+A[i]/i);ys+=imag(t*z);')
    else:
        # On the second curve a(n) is the (-37/n) twist of the level-400 sequence.
        K=2**25
        a=fast(library,2*K+1)
        require(digest(a[:LAST//2])==EXPECTED,'initial coefficients')
        chi=[int(pari(f'kronecker(-37,{2*i+1})')) for i in range(74)]
        expected=list(map(int,pari('ellan(E,5000)')))
        require(expected[::2]==[chi[i%74]*a[i] for i in range(2500)],'twist recurrence')
        m=[math.ceil(133*math.log(10)*N*k/(2*math.pi*math.sqrt(-D)))+1 for k,b in reps]
        require(max(m)<=K,'truncation length')
        q='['+','.join(f'exp(-Pi*(sqrt({-D})+I*{b})/{N*k})' for k,b in reps)+']'
        pari(f'ZZ={q};Z2=vector(#ZZ,i,ZZ[i]^2);M={m};Y=vector(#ZZ);')
        horner=pari('(a,b0)->{my(q,t,n);for(i=1,#ZZ,if(M[i]>b0,q=Z2[i];t=Y[i];'
                    'forstep(k=min(#a,M[i]-b0),1,-1,n=2*(k+b0)-1;'
                    't=t*q+a[k]/n);Y[i]=t));0}')
        chunk=2**17
        for i in reversed(range(K//chunk)):
            start=i*chunk
            horner([a[n]*chi[n%74] for n in range(start,start+chunk)],start)
        pari('ys=sum(i=1,#ZZ,imag(Y[i]*ZZ[i]));')
    # The translate here was selected from a short list. No rounding is trusted.
    require(3*d%h==0,'scale')
    x=pari(f'Z=(I*ys+{j}*V/2)/4+U/2;P=ellztopoint(E,Z);'
           f'bestappr(real((P[1]+r)*({3*d//h})),10^{bound})')
    X=int(x.numerator())
    Z2=int(x.denominator())
    v=math.isqrt(Z2)
    Y2=X**3+15*d*X**2*Z2+45*d*d*X*Z2**2
    require(Y2>0 and v*v==Z2,'rational abscissa test')
    y=math.isqrt(Y2)
    require(y*y==Y2,'integral ordinate test')
    expected=coordinates(next(e for e in read() if e[0]==d))
    require((X,y,v)==expected,('candidate mismatch',d))
    print('Recovered and verified',d,X,y,v)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--recover',type=int,choices=[29785,43401])
    p.add_argument('--library',type=Path)
    args=p.parse_args()
    print('Verified characters',run())
    if args.recover:
        recover(args.recover,args.library)
