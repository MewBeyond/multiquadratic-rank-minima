"""Independent integer audit. Run with Python 3.10+ from any directory."""
from collections import Counter
from functools import cache
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import csv
import json

ROOT = Path(__file__).resolve().parents[1]
TWISTS = (1, -2, 3, 7, -6, -14, 21, -42)
MODULI = (4, 8, 9, 16, 25, 32, 49, 64)
MODELS = (15, -30)


def require(ok, why):
    if not ok:
        raise AssertionError(why)


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def squarefree(n):
    return n != 0 and all(n % (i*i) for i in range(2, isqrt(abs(n)) + 1))


def legendre(n, p):
    a = pow(n, (p-1)//2, p)
    return a if a <= 1 else -1


def trace(a, p):
    """Independent point count by completing the square, including at p=2."""
    a1, a2, a3, a4, a6 = a

    def rhs(x):
        return ((x+a2)*x+a4)*x+a6
    if p == 2:
        return p-sum((y*y+(a1*x+a3)*y-rhs(x)) % 2 == 0
                     for x, y in product(range(2), repeat=2))
    return -sum(legendre((a1*x+a3)**2+4*rhs(x), p) for x in range(p))


def square_classes(d):
    """Signed squarefree divisors of 45*d^2, enumerated without a prime list."""
    b = 45*d*d
    ds = {v for u in range(1, isqrt(b)+1) if b % u == 0
          for v in (u, b//u) if squarefree(v)}
    return [s*v for v in sorted(ds) for s in (1, -1)]


@cache
def primitive(m):
    # Every modulus used here is a prime power.
    return tuple((pow(u,4,m), (u*v)**2 % m, pow(v,4,m))
                 for u in range(m) for v in range(m) if gcd(u,v,m) == 1)


@cache
def squares(m):
    return {n*n % m for n in range(m)}


def obstruct(A,d,t,m):
    b,c = A*d, 45*d*d//t
    if m == 0:
        return t < 0 and b <= 0 and c < 0
    # This check uses every primitive pair, independently of the two affine charts.
    return not any((t*x+b*y+c*z) % m in squares(m) for x,y,z in primitive(m))


def verify_descent():
    explicit = {}
    with (ROOT/'audit'/'descent.csv').open(encoding='ascii', newline='') as f:
        rows = csv.reader(f)
        require(next(rows) == ['d','A','t','modulus'], 'bad header')
        for row in rows:
            d,A,t,m = map(int,row)
            require(m in (0,*MODULI) and (d,A,t) not in explicit, row)
            explicit[d,A,t] = m
    used, report, candidates = Counter(), [], 0
    for d in TWISTS:
        counts = []
        for A in MODELS:
            alive = []
            for t in square_classes(d):
                candidates += 1
                m = explicit.pop((d,A,t), None)
                if m is not None:
                    require(obstruct(A,d,t,m), ('invalid certificate',d,A,t,m))
                    used[m] += 1
                else:
                    require(not any(obstruct(A,d,t,k) for k in (0,*MODULI)),
                            ('missed obstruction',d,A,t))
                    alive.append(t)
            expected = {1,-1,5,-5} if (d,A)==(1,15) else {1,5}
            require(set(alive)==expected,(d,A,alive))
            counts.append(len(alive))
        # Classical two-isogeny identity for the two rational images.
        require(prod(counts) == 4*(1+(d==1)),(d,counts))
        report.append((d, *counts))
    require(not explicit, 'unmatched obstruction rows')
    require(set(TWISTS) == {prod(n**e for n,e in zip((-2,3,7),mask))
                            for mask in product((0,1), repeat=3)},'square classes')
    require(all(5*d < 0 or isqrt(5*d)**2 != 5*d for d in TWISTS), '5 in field')
    require((-9)**3+15*(-9)**2+45*(-9)==9**2,'base point')
    coeff = [0,15,0,45,0]
    cards = []
    for p in (59,83):
        require(prime(p) and (2*3*5*7) % p != 0,'bad prime')
        require(all(legendre(d,p)==1 for d in TWISTS), 'prime does not split')
        cards.append(p+1-trace(coeff,p))
    require(cards == [48,82] and gcd(*cards)==2, cards)
    require(cards[1] % 59 and cards[0] % 83, 'residue characteristic torsion')
    return dict(candidates=candidates, excluded=sum(used.values()),
                moduli=dict(used), rows=report, split_counts=cards)


def subspaces(n):
    """Every subspace of F_2^n as a sorted tuple. No choice of generators is fixed."""
    layer = {(0,)}
    while layer:
        yield from sorted(layer)
        layer = {tuple(sorted(W+tuple(x^t for t in W))) for W in layer
                 for x in range(1,1 << n) if x not in W}


def local_profile(bits, columns):
    result = 0
    for j,c in enumerate(columns):
        if bits >> j & 1:
            result ^= c
    return result


def negative(x, tables):
    # All fixtures here have negative sign at the origin. First coordinate is real.
    flag = 1 ^ (x&1)
    x >>= 1
    for tab in tables:
        flag ^= (tab[x % len(tab)] == '-')
        x //= len(tab)
    require(x==0,'too many local coordinates')
    return flag


def verify_planes():
    models = json.loads((ROOT/'audit'/'curves.json').read_text(encoding='ascii'))
    counts, result = {}, {}
    for m in models:
        if m['sign']==1:
            continue
        tabs = [t[1] for t in m['tables'] if '-' in t[1]]
        n = 1 + sum(len(t).bit_length()-1 for t in tabs)
        if n not in counts:
            counts[n] = list(subspaces(n))
        neg = [negative(x,tabs) for x in range(1 << n)]
        q = max(len(v) for v in counts[n] if sum(neg[x] for x in v)==1)
        require(q==m['q'] and q in (2,4,8),m['label'])
        minima = {}
        for v in counts[n]:
            a = sum(neg[x] for x in v)
            require(a*min(len(v),q) >= len(v), (m['label'],v))
            minima[len(v)] = min(minima.get(len(v),len(v)),a)
        # Repeated local images allow kernel growth even if n is small.
        W = next(v for v in counts[n] if len(v)==q and sum(neg[x] for x in v)==1)
        cols = []
        for t in W:
            if t not in {local_profile(j,cols) for j in range(1<<len(cols))}:
                cols.append(t)
        for k in range(10):
            u = cols[:k]+[0]*max(0,k-len(cols))
            hits = sum(neg[local_profile(i,u)] for i in range(1<<k))
            require(hits*min(1<<k,q)==1<<k,'kernel count')
        result[m['label']] = dict(q=q,columns=cols,planes=len(counts[n]))
    return result


def verify_abstract():
    # Exhaust all predicates containing zero in dimension four, including nonlinear tables.
    planes = [(v,sum(1<<x for x in v)) for v in subspaces(4)]
    require(len(planes)==67,'enumeration')
    cases = equalities = 0
    spaces = {mask for v,mask in planes}
    for support in range(1,1<<16,2):
        q = max(len(v) for v,mask in planes if support & mask == 1)
        for v,mask in planes:
            active = support & mask
            lhs = active.bit_count()*min(q,len(v))
            require(lhs >= len(v),support)
            if lhs==len(v):
                require(active in spaces,('nonlinear equality',support,v))
                equalities += 1
            cases += 1
    return dict(pairs=cases,equalities=equalities)


def verify_signed():
    # Exact finite measures with the extremal allocation of the central mass.
    from fractions import Fraction as Q
    tests = 0
    for D in (2,4,8,16,32):
        for c in (Q(0),Q(1,6*D),Q(1,2*D),Q(1,D),Q(2,D),Q(1)):
            inside = min(Q(1,D), c)
            centre = [inside]+[(c-inside)/(D-1)]*(D-1)
            tails = [(Q(1,D)-z)/2 for z in centre]
            require(all(t>=0 for t in tails) and sum(centre)==c,'invalid measure')
            require(tails[0]==max(Q(0),(Q(1,D)-c)/2),'cell equality')
            for g in range(D):
                chars = [(-1)**((g&i).bit_count()) for i in range(D)]
                require(sum(chars)==D*(g==0),'orthogonality')
                # Reconstruct the three masses observed after each trace flip.
                atoms = [(j,s,tails[j] if s else centre[j])
                         for j in range(D) for s in (-1,0,1)]
                twisted = {s: sum(z for j,t,z in atoms if chars[j]*t==s)
                           for s in (-1,0,1)}
                require(twisted=={-1:(1-c)/2,0:c,1:(1-c)/2},'marginal')
            tests += 1
    return tests


def run():
    return {'descent':verify_descent(),'local_planes':verify_planes(),
            'all_boolean_tests':verify_abstract(),'signed_models':verify_signed()}


if __name__ == '__main__':
    print(json.dumps(run(),indent=2))
