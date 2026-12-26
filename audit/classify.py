"""Test the local criterion against all normalized dyadic and one odd table."""
from itertools import product
from check import ROOT, require, subspaces
import json


def linear(tab):
    return all(tab[x ^ y] == (tab[x] ^ tab[y])
               for x in range(len(tab)) for y in range(len(tab)))


def criterion(g, odd):
    nonlinear = any(not linear(tab) for tab in odd)
    if not nonlinear and linear(g):
        return 2
    corrected = [b ^ int(i != 0) for i,b in enumerate(g)]
    if sum(g) % 2 and (nonlinear or linear(corrected)):
        return 8
    return 4


def run():
    # In coordinates t, y, z compute the true negative set for all inputs.
    # The first bit is real, the next three are dyadic, the last two are odd.
    masks = sorted(((len(V),sum(1 << x for x in V)) for V in subspaces(6)),
                   reverse=True)
    require(len(masks)==2825, 'unexpected subspace count')
    hist = {2:0, 4:0, 8:0}
    for rows in product((0,1), repeat=10):
        g,h = (0,*rows[:7]),(0,*rows[7:])
        negative = sum(1 << x for x in range(64)
                       if 1 ^ (x&1) ^ g[x>>1 & 7] ^ h[x>>4])
        q = next(s for s,m in masks if m & negative == 1)
        require(q == criterion(g,[h]),(q,g,h))
        hist[q] += 1
    # Check the rank-one fixtures with every recorded bad place.
    models = json.loads((ROOT/'audit'/'curves.json').read_text(encoding='ascii'))
    for model in models:
        if model['sign']==1:
            continue
        g,*odd = [[int(c=='-') for c in t] for p,t in model['tables']]
        require(criterion(g,odd)==model['q'],model['label'])
    return dict(table_pairs=sum(hist.values()),subspaces=len(masks),indices=hist)


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
