"""Check the theta identity by point counts through the Sturm bound.

The optional C library multiplies three pairs of series exactly. With
--compare the resulting odd coefficients are compared individually with
the elliptic recurrence. The short test needs only the standard library.
"""
from array import array
import argparse
import ctypes as ct
import hashlib
from math import isqrt, prod
from pathlib import Path
import sys

from check import prime, require, trace

BOUND=120
LAST=46418291
P=2013265921
G=31
EXPECTED='c8d85b4e7c5f571d322f73be661c18360d9ae7bbd28daf4980c01cdeba6bae9f'


def digest(a):
    require(a.itemsize==4,'32-bit integer format')
    if sys.byteorder!='little':
        a=array('i',a)
        a.byteswap()
    return hashlib.sha256(a.tobytes()).hexdigest()


def reference(n):
    # D and E are the odd difference and the even part of a binary theta product.
    def pair(a,b):
        D,E=[0]*(n+1),[0]*(n+1)
        for x in range(-isqrt(n//a),isqrt(n//a)+1):
            v=isqrt((n-a*x*x)//b)
            for y in range(-v,v+1):
                k=a*x*x+b*y*y
                if k%2:
                    D[k]+=1 if x%2 else -1
                else:
                    E[k]+=1
        return D,E
    u,v=pair(1,5)
    x,y=pair(1,25)
    z,w=pair(5,25)
    s,t=pair(2,50)[1],pair(10,10)[1]
    return [sum(u[i]*v[j]+x[i]*(2*s[j]+2*t[j]-3*y[j])+5*z[i]*w[j]
                for i in range(k+1) for j in [k-i]) for k in range(n+1)]


def direct(n):
    # Good traces by enumeration. Additive reduction at two and five.
    a=[0,1]
    for k in range(2,n+1):
        if k%2==0 or k%5==0:
            a.append(0)
        elif prime(k):
            a.append(trace([0,5,0,5,0],k))
        else:
            p=next(i for i in range(3,k,2) if k%i==0)
            m=k//p
            a.append(a[p]*a[m]-(p*a[m//p] if m%p==0 else 0))
    return a


def run():
    require(2*400*3*6//(12*2*5)==BOUND,'index')
    require(prime(P) and P-1==15*2**27 and
            all(pow(G,(P-1)//p,P)!=1 for p in (2,3,5)),'transform modulus')
    for a,b in ((1,5),(1,25),(5,25)):
        for c in (a,4*a):
            for d in (b,4*b):
                for i,j in [(a,b)]+([(2,50),(10,10)] if b==25 and a==1 else []):
                    q=prod((c,d,i,j))
                    require(isqrt(q)**2==q and all(100%t==0 for t in (c,d,i,j)),'level')
    a=direct(BOUND)
    require(reference(BOUND)==[4*x for x in a],'Sturm comparison')
    return dict(bound=BOUND,odd_coefficients=a[1::2])


def fast(path,B):
    require(3<=B<=2**26+1 and B%2==1,'odd truncation')
    k=B//2
    n=1<<(2*k-1).bit_length()
    require(n<=2**26 and P>16*B,'unique signed residues')
    require(ct.sizeof(ct.c_uint)==ct.sizeof(ct.c_int)==4,'C word length')
    lib=ct.CDLL(str(Path(path).resolve(strict=True)))
    f=lib.series
    f.argtypes=[ct.c_uint,ct.c_uint,ct.POINTER(ct.c_uint),ct.POINTER(ct.c_int)]
    f.restype=ct.c_int
    scratch=(ct.c_uint*(3*n+n//2))()
    a=array('i',[0])*k
    rc=f(n,k,scratch,(ct.c_int*k).from_buffer(a))
    require(rc==0,('convolution',rc))
    return a


def compare(path,full=False):
    from central import coefficients
    B=LAST if full else 65537
    # Validate small and irregular lengths including the constant term of each E.
    for t in (3,5,43,121,157,257,599):
        require(list(fast(path,t))==direct(t-1)[1::2],('short convolution',t))
    result=fast(path,B)
    fingerprint=digest(result)
    if full:
        require(fingerprint==EXPECTED,'unexpected theta coefficients')
    print('Theta coefficients',len(result),fingerprint,flush=True)
    other,count=coefficients(B)
    require(result==other,'Disagreement with the elliptic recurrence')
    print('Odd primes',count,'all odd coefficients agree.')


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--compare',metavar='LIBRARY')
    p.add_argument('--full',action='store_true')
    args=p.parse_args()
    require(not args.full or args.compare,'--full needs --compare')
    print('Sturm comparison through',run()['bound'])
    if args.compare:
        compare(args.compare,args.full)
