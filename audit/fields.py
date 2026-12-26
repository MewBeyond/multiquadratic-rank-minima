"""Independent PARI discriminants, twist signs, and finite Frobenius tests."""
import json
from math import prod
from cypari import pari
from check import require, legendre
from labels import local_basis, classes, factor_disc, FREE, sign37, character
from pari_checks import disc


def verify_fields():
    pari('E=ellinit([0,0,1,-1,0]);')
    count=signs=0
    for n in range(1,5):
        assignments=[[],[(FREE[0],(1<<n)-1)],
                     [(p,1<<(i%n)) for i,p in enumerate(FREE)]]
        for data in assignments:
            basis=local_basis(n,data)
            values=classes(basis)
            expr='x^2-('+str(basis[0])+')'
            for d in basis[1:]:
                expr=f'polcompositum({expr},x^2-({d}))[1]'
            d=prod(factor_disc(x) for x in values)
            m=pari(f'P={expr}; [poldegree(P),abs(nfdisc(P))]')
            require(int(m[0])==1<<n and int(m[1])==d,('field',n))
            count+=1
            for v in values:
                w=int(pari(f'ellrootno(elltwist(E,{disc(v)}))'))
                require(w==sign37(v),('root',v))
                signs+=1
    return count,signs


def prime_sample(X):
    """Positive integer weights to test the finite inequalities, not the RH bound."""
    pari('E=ellinit([0,0,1,-1,0]);')
    data=pari(f'my(v=List());forprime(p={X}+1,{2*X}-1,'
              'listput(v,[p,ellap(E,p)]));Vec(v)')
    out=[]
    for pair in data:
        p,a=map(int,pair)
        if (2*37*3*5*7)%p==0:
            continue
        g=sum(int(legendre(d,p)==-1)<<i for i,d in enumerate((3,5,7)))
        out.append((g,p,a,((p-X)*(2*X-p))**2))
    return out


def signed(data):
    X=sum(w for _,_,_,w in data)
    all_cases=certified=0
    details=[]
    for n in (1,2,3):
        D=1<<n
        # The exact cut epsilon*x_p > 1/(8D) is equivalent to the positive
        # sign and 16*D^2*a_p^2 > p. Use the larger central bound 1/(6D).
        central=sum(w for _,p,a,w in data if 16*D*D*a*a<=p)
        tail=[[0,0] for _ in range(D)]
        even=[0]*D
        odd=[0]*D
        for g,p,a,w in data:
            y=0 if 16*D*D*a*a<=p else (1 if a>0 else -1)
            if y:
                tail[g%D][int(y>0)]+=w
            for j in range(D):
                z=(-1)**character(g,j)
                even[j]+=w*z
                odd[j]+=w*z*y
        # eta is the smallest common absolute row error rounded upwards.
        eta=max([abs(even[0]-X),central-X//(6*D)]+
                [abs(v) for v in even[1:]]+[abs(v) for v in odd])
        for g in range(D):
            for T in tail[g]:
                require(12*D*T >= 5*X-18*D*eta,'signed inequality')
                all_cases+=1
                if D*eta*9<=X:
                    require(4*D*T >= X,'quarter')
                    certified+=1
        details.append(dict(D=D,eta_over_mass=round(eta/X,7),
                            min_tail_over_mass=round(min(map(min,tail))/X,7)))
    # Check both signs and all nontrivial characters, using the D=2 threshold.
    tests=0
    for j in range(1,8):
        for sign in (-1,1):
            seen=sum(w for g,p,a,w in data if character(g,j) and sign*a>0 and 64*a*a>p)
            require(8*seen>=X,('robust generation',j,sign))
            tests+=1
    require(certified>0,'no small-error case')
    return dict(primes=len(data),cells_and_signs=all_cases,small_error=certified,
                generating_tests=tests,profiles=details)


def run():
    count,signs=verify_fields()
    return dict(fields=count,twist_signs=signs,signed=signed(prime_sample(120000)))


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
