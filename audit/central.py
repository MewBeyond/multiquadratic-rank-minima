"""Integer enclosures of 128 critical values or derivatives.

No floating point approximation is used to choose an endpoint. The only
elliptic-curve operations required of PARI are integer conductor, sign,
and coefficient computations. Run with --write only to make a new snapshot.
"""
from array import array
from fractions import Fraction
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import argparse
import json

from cypari import pari
from check import legendre, prime, require, trace
from inert import root, supported
from labels import classes, squareclass
from pari_checks import disc
from theta import digest, EXPECTED

Q=1<<88
DIRECTIONS=(-2,3,5,7,17,23,37)
FILE=Path(__file__).with_suffix('.json')


def up(x,y):
    return -((-x)//y)


def arctan(q):
    # The partial sum ends in a negative term.
    a=sum(Fraction((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(24))
    return a,a+Fraction(1,49*q**49)


def pi_interval():
    a,b=arctan(5)
    c,d=arctan(239)
    l,u=16*a-4*d,16*b-4*c
    return l.numerator*Q//l.denominator,up(u.numerator*Q,u.denominator)


PI_LO,PI_HI=pi_interval()


def parameter(d):
    h=squareclass([3,d])
    N=(1600 if d%2==0 else 200 if d%4==1 else 400)*(abs(h)//gcd(h,10))**2
    t=isqrt(N*Q*Q)
    c0=2*PI_LO*Q//(t+1)
    c1=up(2*PI_HI*Q,t)
    require(0<c0<c1<Q//2,'conductor range')
    B=up(24*Q,c0)|1
    return h,N,c0,c1,B


def exp_bounds(lo,hi,mul=1,div=1):
    def approx(c,k):
        x=Fraction(-c*mul,Q*div)
        y=s=Fraction(1)
        for j in range(1,k+1):
            y=y*x/j
            s+=y
        return s
    l=approx(hi,29)
    u=approx(lo,28)
    a=l.numerator*Q//l.denominator
    b=up(u.numerator*Q,u.denominator)
    require(0<a<b<Q and 0<lo<hi and hi*mul<Q*div,'Taylor bounds')
    return a,b


def prime_rows(last):
    pari('E0=ellinit([0,5,0,5,0]);')
    for start in range(3,last+1,200000):
        end=min(start+199999,last)
        pari(f'U=primes([{start},{end}]);Y=vector(#U,i,ellap(E0,U[i]));')
        for p,b in zip(pari('U'),pari('Y')):
            p,b=int(p),int(b)
            require(b*b<=4*p,('Hasse',p,b))
            if p<2500:
                require(prime(p) and b==trace([0,5,0,5,0],p),('trace',p))
            yield p,b


def coefficients(B):
    """Odd coefficients of the untwisted model, indexed by n//2."""
    a=array('i',[0])*(B//2)
    require(a.itemsize>=4 and 2*B<1<<31,'integer storage')
    a[0]=1
    for p in range(3,isqrt(B-1)+1,2):
        if not a[p//2]:
            for j in range((p*p)//2,len(a),p):
                a[j]=p
    rows=prime_rows(B-1)
    count=0
    for j in range(1,len(a)):
        n=2*j+1
        if a[j]==0:
            p,b=next(rows)
            require(n==p,('prime sequence',n,p))
            a[j]=b
            count+=1
        else:
            p=a[j]
            m=n//p
            b=a[p//2]*a[m//2]
            if m%p==0 and p!=5:
                b-=p*a[(m//p)//2]
            a[j]=b
    require(next(rows,None) is None,'prime inventory')
    return a,count


@cache
def twist_table(h):
    """Two short periodic factors of (h/n) on odd n, by reciprocity."""
    primes=[p for p in DIRECTIONS[1:] if h%p==0]
    require(prod(primes)*(2 if h%2==0 else 1)==abs(h),('support',h))
    small=[p for p in primes if p<17]
    large=[p for p in primes if p>=17]
    signs=int(h<0)+sum(p%4==3 for p in primes)
    def f(n):
        y=-1 if signs%2 and n%4==3 else 1
        if h%2==0 and n%8 in (3,5):
            y=-y
        return y*prod(legendre(n,p) for p in small)
    t=tuple(f(2*j+1) for j in range(4*prod(small)))
    u=tuple(prod(legendre(2*j+1,p) for p in large) for j in range(prod(large)))
    return t,u


def interval(d,a):
    h,N,c0,c1,B=parameter(d)
    s=root(d)
    require(supported(d),('outside support',d))
    p=pari(f'T=elltwist(E,{disc(d)});[ellglobalred(T)[1],ellrootno(T)]')
    require([int(x) for x in p]==[N,s],('local data',d,N,s))
    t,u=twist_table(h)
    m,l=len(t),len(u)
    probe=pari(f'ellan(T,{min(B-1,1100)})')
    for n,val in enumerate(probe,1):
        j=n//2
        b=0 if n%2==0 else a[j]*t[j%m]*u[j%l]
        require(b==int(val),('coefficient',d,n,b,int(val)))
    z0,z1=exp_bounds(c0,c1)
    step0,step1=exp_bounds(c0,c1,2)
    vl,vu=z0,z1
    lo=hi=0
    if s==1:
        for j in range(B//2):
            b=a[j]*t[j%m]*u[j%l]
            n=2*j+1
            if b>=0:
                lo+=b*vl//n
                hi+=up(b*vu,n)
            else:
                lo+=b*vu//n
                hi+=up(b*vl,n)
            vl=vl*step0//Q
            vu=up(vu*step1,Q)
        tail=up(4*vu*Q,Q-z1)
    else:
        # On [n,n+2) the partial sum is constant because a_(n+1)=0.
        # Refine the initial intervals before the kernel becomes small.
        fine=256
        r0,r1=exp_bounds(c0,c1,2,fine)
        lower=upper=0
        for j in range(B//2):
            b=a[j]*t[j%m]*u[j%l]
            n=2*j+1
            lower+=b*Q//n
            upper+=up(b*Q,n)
            if j<128:
                for i in range(n*fine,(n+2)*fine,2):
                    wl=vl*r0//Q
                    wu=up(vu*r1,Q)
                    lo+=2*lower*wl//(i+2) if lower>=0 else 2*lower*vu//i
                    hi+=up(2*upper*vu,i) if upper>=0 else up(2*upper*wl,i+2)
                    vl,vu=wl,wu
            else:
                wl=vl*step0//Q
                wu=up(vu*step1,Q)
                lo+=2*lower*wl//(n+2) if lower>=0 else 2*lower*vu//n
                hi+=up(2*upper*vu,n) if upper>=0 else up(2*upper*wl,n+2)
                vl,vu=wl,wu
        lo,hi=lo//Q,up(hi,Q)
        tail=up(4*vu*Q,c0)
    L=2*lo-tail
    H=2*hi+tail
    require(L<=H and 0<=vl<=vu,('interval',d))
    return dict(d=d,N=N,sign=s,cutoff=B,lower=L,upper=H,tail=tail)


def run(short=False,verbose=False):
    pari.allocatemem(16000000,100000000,silent=True)
    pari('E=ellinit([0,15,0,45,0]);')
    ds=sorted(classes(DIRECTIONS),key=lambda d:parameter(d)[-1])
    require(len(ds)==len(set(ds))==128,'character count')
    if short:
        ds=[d for d in ds if parameter(d)[-1]<560000]
    B=parameter(ds[-1])[-1]
    a,nprimes=coefficients(B)
    if not short:
        require(digest(a)==EXPECTED,'odd coefficient table')
    rows=[]
    for d in ds:
        row=interval(d,a)
        rows.append(row)
        if verbose:
            print(len(rows),d,row['N'],row['cutoff'],row['lower']*1000//Q,
                  up(row['upper']*1000,Q),flush=True)
        require(row['lower']>0,('positivity',d,row))
    if not short:
        require(sum(r['sign']==-1 for r in rows)==16,'odd characters')
    return dict(scale=Q,odd_primes=nprimes,rows=rows)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    p.add_argument('--small',action='store_true')
    p.add_argument('--verbose',action='store_true')
    args=p.parse_args()
    require(not(args.write and args.small),'partial snapshot')
    data=run(args.small,args.verbose)
    if args.write:
        FILE.write_text(json.dumps(data,indent=2)+'\n',encoding='ascii',newline='\n')
    elif not args.small:
        require(data==json.loads(FILE.read_text(encoding='ascii')),'snapshot mismatch')
    print('Positive enclosures',len(data['rows']),'odd prime traces',data['odd_primes'])
