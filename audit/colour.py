"""Test Theorem I using PARI root numbers and independent graph partitions."""
from itertools import combinations, product
from math import prod
import json
from cypari import pari
from check import require, prime
from pari_checks import disc

PRIMES = (31, 47, 79, 127)
EDGES = tuple(combinations(range(4),2))


def sign_data():
    require(all(prime(p) and p % 16 == 15 for p in PRIMES),'vertex primes')
    for a in (2,8):
        N=int(pari(f'ellglobalred(ellinit([{a},0]))[1]'))
        require(N==256,('dyadic conductor',a,N))

    # Choose the two signs exactly as in the statement.
    signs=[int(pari(f'ellrootno(ellinit([{a},0]))')) for a in (2,98)]
    require(sorted(signs)==[-1,1],signs)
    a,b=[(2,98)[signs.index(i)] for i in (1,-1)]
    models=[a]+[b*PRIMES[u]*PRIMES[v] for u,v in EDGES]
    pari('curves=vector(7,i,ellinit(['+str(models)+'[i],0]));')
    roots={}
    tested=0
    # Include negative d, both dyadic valuations, several unit classes,
    # the twisting prime and every pattern at the four vertices.
    entries=(-1,2,3,5,7,*PRIMES)
    base={}
    for bits in product((0,1),repeat=len(entries)):
        d=prod(p for p,t in zip(entries,bits) if t)
        s=tuple(int(x)==-1 for x in pari(
            f'vector(7,i,ellrootno(elltwist(curves[i],{disc(d)})))'))
        mask=sum(b<<j for j,b in enumerate(bits[-4:]))
        row=tuple(int(t) for t in s[1:])
        expected=tuple(1^s[0]^bits[5+u]^bits[5+v] for u,v in EDGES)
        require(row==expected,('edge signs',d,row,expected))
        require(roots.setdefault((s[0],mask),row)==row,('sign consistency',d))
        base[bits]=s[0]
        tested+=len(s)
    require(len(roots)==32,'all columns, both base signs')
    single=[base[tuple(int(i==j) for i in range(len(entries)))] for j in range(len(entries))]
    for key,value in base.items():
        require(value==sum(x*y for x,y in zip(key,single))%2,('linearity',key))
    return [roots[(False,m)] for m in range(16)],models,tested


def partitions(n, prefix=(0,)):
    """Restricted growth strings for unlabelled partitions."""
    if len(prefix)==n:
        yield prefix
        return
    for c in range(max(prefix)+2):
        yield from partitions(n,(*prefix,c))


def run():
    rows,models,tested=sign_data()
    totals=[]
    for n in (1,2,3):
        D=1<<n
        # Evaluate the excess on every edge directly from PARI columns.
        # Repeated local columns count with multiplicity in the global sum.
        columns=[]
        for z in product(range(16),repeat=n):
            V=[0]
            for b in z:
                V.extend([x^b for x in V])
            delta=tuple(sum(rows[x][j] for x in V)-D//2 for j in range(6))
            require(all(t in (0,D//2) for t in delta),'edge cost')
            columns.append(delta)
        cases=0
        possible=0
        for r in range(1,5):
            edges=[j for j,(_,v) in enumerate(EDGES) if v<r]
            for graph in range(1<<len(edges)):
                which=[j for i,j in enumerate(edges) if graph>>i&1]
                value=min(sum(x[j] for j in which) for x in columns)
                mono=min(sum(z[EDGES[j][0]]==z[EDGES[j][1]] for j in which)
                         for z in partitions(r) if max(z)<D)
                require(value==D//2*mono,(r,graph,n,mono,value))
                possible+=int(value==0)
                cases+=1
        totals.append(dict(degree=D,graphs=cases,possible=possible,patterns=len(columns)))
    # Up through four vertices, non-bipartite means containing a triangle.
    # On four vertices inclusion-exclusion counts 4*8-6*2+4-1 such graphs.
    bipartite=1+2+7+(64-(4*8-6*2+4-1))
    require([t['possible'] for t in totals]==[bipartite,75,75],totals)
    return dict(coefficients=models,twist_signs=tested,comparisons=totals)


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
