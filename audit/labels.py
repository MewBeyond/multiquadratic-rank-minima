"""Exact finite tests of weighted labels, field recovery and the tilt argument."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod, gcd
from functools import cache
import json

from check import legendre, require, prime, squarefree

# Curve 37.a1, with the first two columns spanning an optimal local plane.
PAIRS = ((3,5),(7,11),(13,17),(19,23))
FREE = (41,43,47)
SIGN = (1,-1,1,1)
VAL37 = (0,1,0,0)
UNIT37 = (-1,1,1,1)


def character(x,g):
    return (x & g).bit_count() % 2


@cache
def squarefree_cached(d):
    return squarefree(d)


@cache
def corrections():
    return tuple(p for p in range(53,3000) if prime(p))


def local_basis(n,assignment):
    # Select all correction factors from this fixed list before varying labels.
    auxiliary = corrections()
    values = []
    for i in range(n):
        z = SIGN[i]*prod(PAIRS[i])*prod(p for p,g in assignment if g>>i & 1)
        c = next(p for p in auxiliary if (z*p*37**VAL37[i]) % 8 == 1 and
                 legendre(z*p,37) == UNIT37[i])
        d = z*c*37**VAL37[i]
        require(squarefree_cached(d), ('squarefree',d))
        require((d%8)==1,'dyadic correction')
        values.append(d)
    return tuple(values)


def squareclass(values):
    a = 1
    for v in values:
        a = a*v//gcd(a,v)**2
    return a


def classes(basis):
    return tuple(squareclass(v for i,v in enumerate(basis) if x>>i&1)
                 for x in range(1<<len(basis)))


def factor_disc(d):
    return abs(d if d%4==1 else 4*d)


def sign37(d):
    # 37.a1 is negative at the base, with normalized table +-++ at 37.
    pbit = (d%37!=0 and legendre(d,37)==-1)
    return -1 if 1 ^ (d<0) ^ pbit else 1


def recover(V,n):
    basis = []
    for i in range(n):
        hits = [d for d in V if all((d%p==0)==(j==i)
                for j,(p,q) in enumerate(PAIRS[:n]))]
        require(len(hits)==1,'coordinate recovery')
        basis.append(hits[0])
        require(all((hits[0]%q==0)==(j==i)
                for j,(p,q) in enumerate(PAIRS[:n])),'paired valuations')
    return [(p,g) for p in FREE if
            (g:=sum(1<<i for i,d in enumerate(basis) if d%p==0))]


def label_tests(n):
    ell,m = 1<<(n-1),(1<<n)-1
    seen = set()
    cells = 0
    for k in range(len(FREE)+1):
        for primes in combinations(FREE,k):
            marginal = {x:Counter() for x in range(1,m+1)}
            assignments = 0
            for g in product(range(1,m+1),repeat=k):
                data = list(zip(primes,g))
                d = local_basis(n,data)
                V = classes(d)
                key = tuple(sorted(V))
                require(len(set(V))==1<<n and key not in seen,'independence')
                seen.add(key)
                require(recover(key,n)==data,'reconstruction')
                require(sum(sign37(v)==-1 for v in V)==1<<max(n-2,0),'profile')
                # Record each of the 2^n-1 projections and the discriminant exponent.
                disc = prod(factor_disc(v) for v in V)
                for p in primes:
                    require(disc%(p**ell)==0 and disc%(p**(ell+1))!=0,'conductor product')
                for x in range(1,m+1):
                    mask = sum(character(x,h)<<i for i,h in enumerate(g))
                    require(all((V[x]%p==0)==bool(mask>>i&1)
                            for i,p in enumerate(primes)),'projection')
                    marginal[x][mask] += 1
                assignments += 1
            require(assignments==m**k,'total')
            for x,c in marginal.items():
                for mask in range(1<<k):
                    expected = Q(m-ell,ell)**(k-mask.bit_count())
                    require(Q(c[mask],ell**k)==expected,'cancelled weight')
                    cells += 1
    return dict(dimension=n,objects=len(seen),marginals=cells)


def test_tilt():
    # The test is independent of the prime asymptotics. z, w and all moments
    # are rational, including the rescaling needed for an arbitrary first gap.
    tests = 0
    for ell,a,t in product((2,4,8),(2,3,5),range(1,80)):
        m=2*ell-1
        counts = [(m**k, Q(1,ell**k), Q(a**k)) for k in range(7)]
        gap = sum(r*w*(z-t) for r,w,z in counts)
        if gap<=0:
            continue
        B=sum(r*w*z*z for r,w,z in counts)/gap
        tall=sum(r*w for r,w,z in counts if z>t)
        require(gap<=B*tall,'tilt lower bound')
        bonus=min(1/w for r,w,z in counts if z>t)
        items=sum(r for r,w,z in counts if z>t)
        # Delete the maximal integer number of heaviest surviving labels
        # allowed by the loss bound (up to one whole weight class).
        lost=min(int(gap*bonus/(2*B)), next(r for r,w,z in counts if z>t))
        require(gap*bonus <= 2*B*(items-lost),'field bound')
        tests+=1
    return tests


if __name__=='__main__':
    print(json.dumps(dict(fields=[label_tests(n) for n in range(1,5)],
                          tilt_checks=test_tilt()),indent=2))
