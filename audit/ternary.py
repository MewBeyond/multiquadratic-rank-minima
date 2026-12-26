"""Check 358 ternary-form calibrations by primitive elliptic L-series.

Only three versioned data files are read. No code from the other repository
is executed. See README.md for the revision and the input directory layout.
"""
from fractions import Fraction
from hashlib import sha256
from math import isqrt
from pathlib import Path
import argparse
import json
import re

from cypari import pari
from central import arctan, up
from check import require


FILES = {
    'paper/anchors-table.tex':'ca7f64077912006b7ea00daf5bcfcce06ae9bb5961b3b90f2d7ac2ad980839f1',
    'data/packets.json':'9bd7258cb5835599b29cdcecf1260fa1fcfaa8c57aa50541e9c31840be00e96a',
    'data/symbols.json':'c9e4fa64e9ab3baf135ce34bc55735d4da1ab41ff07bccb8d50aa11512a282ba',
}
Q=1<<128


def load(root,name):
    raw=(root/name).read_bytes().replace(b'\r\n',b'\n')
    require(sha256(raw).hexdigest()==FILES[name],('different version',name))
    return raw.decode('utf-8')


def kernel(N):
    # Enclose exp(-pi/sqrt(N)), then square. This includes levels below 40.
    a,b=arctan(5)
    c,d=arctan(239)
    t=isqrt(N*Q*Q)
    left=(16*a-4*d)*Q/(t+1)
    right=(16*b-4*c)*Q/t
    require(0<left<right<1,'Taylor range')

    def taylor(z,k):
        s=w=Fraction(1)
        for j in range(1,k+1):
            w=-w*z/j
            s+=w
        return s

    l=taylor(right,35)**2
    h=taylor(left,34)**2
    lo=Q*l.numerator//l.denominator
    hi=up(Q*h.numerator,h.denominator)
    require(0<lo<hi<Q,'propagation range')
    return lo,hi


def enclose(model,D,N):
    # All model entries and D have been converted to Python integers.
    res=pari(f'E=elltwist(ellinit({model}),{D});[ellglobalred(E)[1],ellrootno(E)]')
    require(list(map(int,res))==[N,1],('conductor or sign',model,D))
    K=11*(isqrt(N)+1)
    lo,hi=kernel(N)
    a,b=lo,hi
    lower=upper=0
    coeff=pari(f'ellan(E,{K})')
    require(len(coeff)==K,'coefficient list')
    for n,z in enumerate(coeff,1):
        v=int(z)
        require(abs(v)<=2*n,('coefficient',n,v))
        lower+=v*(a if v>=0 else b)//n
        upper+=up(v*(b if v>=0 else a),n)
        a=a*lo//Q
        b=up(b*hi,Q)
    # At this point b/Q bounds r^(K+1), with r=exp(-2*pi/sqrt(N)).
    tail=up(4*b*Q,Q-hi)
    lower=2*lower-tail
    upper=2*upper+tail
    require(0<lower<=upper,('positive central interval',D))
    return lower,upper,K


def verify(root):
    table=load(root,'paper/anchors-table.tex')
    models={k:list(map(int,v.split(','))) for k,v in
            re.findall(r'\\ec\{(\d+[a-z])\} & \$\[([0-9,-]+)\]\$',table)}
    forms=json.loads(load(root,'data/packets.json'))
    ref=json.loads(load(root,'data/symbols.json'))
    require(len(models)==13 and set(ref)==set(models),'rational newforms')
    rows=[(k,int(z['D']),int(z['N']),*map(int,z['L14'])) for f in forms.values()
          for w in f['rows'] for k,z in w['active'].items()]
    targets={(k,D):(N,a,b) for k,D,N,a,b in rows}
    require(len(rows)==358 and len(set(rows))==len(targets)==234,'calibration count')
    require(set(targets)=={(k,int(D)) for k,v in ref.items() for D in v['ratios']},
            'symbol targets')
    cache={}
    def evaluate(k,D,N):
        if (k,D) not in cache:
            cache[k,D]=(*enclose(models[k],D,N),N)
        l,h,terms,level=cache[k,D]
        require(level==N,'repeated conductor')
        return l,h

    for k in sorted(ref):
        s=ref[k]
        D0=int(s['D'])
        l0,h0=evaluate(k,D0,int(s['N']))
        for key,(M,P,mu) in s['ratios'].items():
            D=int(key)
            N,a,b=targets[k,D]
            l,h=evaluate(k,D,N)
            require(b==a+1 and 0<a*Q<=l*10**14<=h*10**14<b*Q,
                    ('central interval',k,D))
            m=Fraction(mu)
            require(m>0 and m.denominator==1 and
                    m==abs(int(M)*Fraction(s['euler'])/(int(s['M'])*Fraction(P))),
                    ('Euler correction',k,D))
            # The exact formula for the integer ratio is a separate theorem.
            # Compute an interval for its square directly, with no period input.
            v=int(m)
            require((v-1)**2*abs(D0)*h0*h0<abs(D)*l*l<=v*v*abs(D0)*h0*h0 and
                    v*v*abs(D0)*l0*l0<=abs(D)*h*h<(v+1)**2*abs(D0)*l0*l0,
                    ('period ratio',k,D))
        print(k,len(s['ratios']),'targets verified',flush=True)
    values=[[k,d,*z] for (k,d),z in sorted(cache.items())]
    return dict(scale=Q,models=len(models),targets=len(targets),calibrations=len(rows),
                terms=sum(v[2] for v in cache.values()),rows=values)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('directory',type=Path)
    args=p.parse_args()
    data=verify(args.directory)
    expected=json.loads(Path(__file__).with_suffix('.json').read_text(encoding='utf-8'))
    require(data==expected,'primitive interval snapshot')
    print('Primitive pairs',len(data['rows']),'terms',data['terms'],
          'calibrations',data['calibrations'])
