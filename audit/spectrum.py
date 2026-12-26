"""Finite tests of the field formula and prime-factor sieve of Theorem K."""
from collections import Counter
from math import isqrt
import json
from check import legendre, prime, require, subspaces


def dot(x,y):
    return (x & y).bit_count()%2


def closure(rows):
    span={0}
    for x in rows:
        span.update([u^x for u in span])
    return span


def patterns():
    # In the full field with generators 2,3,5 test all subfields, supports,
    # and possible visible quadratic directions. For a binary support S,
    # the stabilizer fixes each nonzero projection individually.
    number=directions=0
    for V in subspaces(3):
        for mask in range(1<<len(V)):
            R=[x for j,x in enumerate(V) if mask>>j&1]
            for b in range(8):
                basis=R+([b] if b in V else [])
                predicted=closure(basis)
                stabilizer=[g for g in range(8) if not any(dot(g,x) for x in basis)]
                fixed={x for x in V if all(not dot(g,x) for g in stabilizer)}
                require(predicted==fixed,'visible span')
                # If b is outside V, the lift to the full field can still
                # be chosen trivial on b. Test every separating direction.
                for x in set(V)-fixed:
                    require(any(dot(g,x) and not dot(g,b) for g in stabilizer),
                            'restriction of a splitting Frobenius')
                    directions+=1
                number+=1
    return dict(cases=number,directions=directions)


def classes(p):
    return sum((legendre(x,p)==-1)<<j for j,x in enumerate((2,3,5)))


def sieve():
    # Squarefree m <= Y. Work with the exact rational weight 1/3.
    Y=4096
    primes=[p for p in range(2,Y+1) if prime(p)]
    table={p:classes(p) for p in primes if p not in (2,3,5,37)}
    counts=Counter(table.values())
    require(len(counts)==8 and min(counts.values())>=2,'two primes for each class')
    factors={m:[p for p in primes if m%p==0] for m in range(1,Y+1)}
    squarefree={m:ps for m,ps in factors.items() if all(m%(p*p) for p in ps)}
    power=max(map(len,squarefree.values()))
    checks=0
    for g in range(8):
        order=lambda ps:sum(table.get(p)==g for p in ps)
        weight={m:3**(power-order(ps)) for m,ps in squarefree.items()}
        # Test the convolution coefficient of each formal log p separately.
        lhs=Counter()
        for m,ps in squarefree.items():
            for p in ps:
                lhs[p]+=weight[m]
        for p in primes:
            rhs=sum(weight.get(m,0) for m in range(1,Y//p+1))
            require(lhs[p]<=rhs,'log-weighted convolution')
            checks+=1
        fail=sum(m>isqrt(Y) and order(ps)<2 for m,ps in squarefree.items())
        total=sum(w for m,w in weight.items() if m>isqrt(Y))
        require(fail*3**(power-1)<=total,'sieve threshold')
    return dict(bound=Y,prime_rows=checks,counts=[counts[g] for g in range(8)])


def run():
    return dict(spans=patterns(),sieve=sieve())


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
