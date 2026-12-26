"""Uniform descent and discriminant counts for the support in Theorems M and N."""
from collections import Counter
from functools import cache
from itertools import product
from math import gcd, prod
import json
from cypari import pari

from check import require, prime, legendre, subspaces, trace
from labels import character, squareclass, classes
from pari_checks import bits, disc


def factors(n):
    require(n>0,'positive argument')
    result=[]
    p=2
    while p*p<=n:
        if n%p==0:
            n//=p
            if n%p==0:
                return None
            result.append(p)
        p+=1
    if n>1:
        result.append(n)
    return tuple(result)


def supported(n):
    ps=factors(abs(n))
    return ps is not None and all(p in (2,5) or legendre(5,p)==-1 for p in ps)


def psi(d):
    return int(d<0)^int(d%2==0)


def root(d):
    return -1 if psi(d)==int(bits(d,2)!=0) else 1


def anisotropic(limit):
    count=0
    for p in range(3,limit+1,2):
        if not prime(p) or legendre(5,p)!=-1:
            continue
        for A in (5,-10):
            require(all((z*z+A*z+5)%p for z in range(p)),('isotropy',p,A))
            count+=1
    # A finite check of the leading term and the unit for v_5(h)=0,1.
    tests=0
    for a,k,e,x,h in product((5,-10),range(-12,13),range(2),range(1,5),range(1,5)):
        v=min(2*k,1+e+k,1+2*e)
        unit=(x*x*5**(2*k-v)+a//5*h*x*5**(1+e+k-v)+h*h*5**(1+2*e-v))%5
        require(unit in (1,4),'unit part at five')
        tests+=1
    return dict(odd_bound=limit,quadratic_forms=count,units=tests)


@cache
def squares(m):
    return frozenset(x*x%m for x in range(m))


def empty_chart(t,b,c,m):
    s=squares(m)
    return all((u*z*z+b*z+v)%m not in s for u,v in ((t,c),(c,t)) for z in s)


def local_test():
    rows=classes_checked=removed=0
    for d in range(-110,111):
        if not d or not supported(d):
            continue
        h=squareclass([3,d])
        require(abs(h) in (3*abs(d),abs(d)//3),'rescaling')
        primes=factors(abs(h))
        supp=set(primes)|{5}
        mods=[625]+[p*p for p in sorted(supp) if p not in (2,5)]
        sizes=[]
        for A in (5,-10):
            surviving=[]
            for flags in product((0,1),repeat=len(supp)):
                r=prod(p for p,y in zip(sorted(supp),flags) if y)
                for t in (r,-r):
                    classes_checked+=1
                    c=5*h*h//t
                    if ((t<0 and A*h<0) or any(empty_chart(t,A*h,c,m) for m in mods)):
                        removed+=1
                        continue
                    surviving.append(t)
            require(set(surviving)<={1,-1,5,-5},(d,A,surviving))
            require({1,5}<=set(surviving),(d,A,'endpoints'))
            sizes.append(len(surviving))
            rows+=1
        require(prod(sizes)<=8,(d,sizes))
    return dict(rows=rows,candidates=classes_checked,excluded=removed)


def twists(limit):
    pari('E=ellinit([0,15,0,45,0]);J=ellinit([0,-30,0,45,0]);')
    counts=Counter()
    for i in range(1,limit+1):
        fs=factors(i)
        if fs is None:
            continue
        ok=supported(i)
        for d in (i,-i):
            r=pari(f'[ellrootno(elltwist(E,{disc(d)})),ellrootno(elltwist(J,{disc(d)}))]')
            require(int(r[0])==int(r[1])==root(d),('root',d))
            counts['all']+=1
            if ok:
                counts['negative' if root(d)<0 else 'positive']+=1
    rows=[]
    for p in (7,11):
        a=trace([0,15,0,45,0],p)
        # A direct count over F_p[sqrt(q)], without using the trace recurrence.
        q=next(i for i in range(2,p) if legendre(i,p)<0)
        el=list(product(range(p),repeat=2))
        def mul(x,y):
            return ((x[0]*y[0]+q*x[1]*y[1])%p,(x[0]*y[1]+x[1]*y[0])%p)
        sq=Counter(mul(x,x) for x in el)
        total=1
        for x,y in el:
            u,v=mul((x,y),((x+15)%p,y))
            total+=sq[mul((x,y),((u+45)%p,v))]
        require(total==(p+1)**2-a*a,('quadratic extension',p))
        rows.append([p,p+1-a,total])
    require(rows==[[7,10,60],[11,8,128]],rows)
    return dict(bound=limit,characters=dict(counts),good_primes=rows)


def geometry():
    c=classes((-1,2,3,5,7,13))
    stats=Counter()
    for v in subspaces(6):
        if len(v)<8:
            continue
        support=[c[x] for x in v]
        cost=sum(root(t)==-1 for t in support)
        admissible=not any(psi(t) for t in support) and len({bits(t,2) for t in support})==8
        require(cost*8>=len(v) and (cost*8==len(v))==admissible,'minimizing planes')
        stats[len(v),admissible]+=1
    return [[k,s,v] for (k,s),v in sorted(stats.items())]


def character_gap():
    hist=Counter()
    for chi in range(64):
        weights=[]
        for a in range(4):
            val=0
            for g in range(1,8):
                h=sum(a<<(2*i) for i in range(3) if g>>i&1)
                val+=(-1)**character(h,chi)
            weights.append(val)
        require(set(weights)<={7,-1} and (sum(weights)==28)==(chi==0),'Euler coefficients')
        hist[sum(weights)]+=1
    return dict(hist)


def octic(y):
    # X=(16*y)^4. Use all vectors at five, including the zero vector.
    fields=Counter()
    rows=ending=0
    for R in range(1,y+1,2):
        ps=factors(R)
        if ps is None or not all(legendre(5,p)==-1 for p in ps):
            continue
        for labels in product(range(1,8),repeat=len(ps)):
            w=[prod(p for p,g in zip(ps,labels) if g>>i&1) for i in range(3)]
            for v in range(8 if 5*R<=y else 1):
                odds=[t*5**(v>>i&1) for i,t in enumerate(w)]
                for u in range(1,8):
                    base=[t*(-2)**(u>>i&1) for i,t in enumerate(odds)]
                    c=classes(base)
                    if len({bits(t,2) for t in c})!=8:
                        continue
                    require(len(set(c))==8 and sum(root(t)<0 for t in c)==1,'surjection')
                    require(abs(prod(disc(t) for t in c))==(16*R*(5 if v else 1))**4,'discriminant')
                    rows+=1
                    fields[tuple(sorted(c))]+=1
                    ending+=int(base[2]==5)
    require(len(fields)>0 and set(fields.values())=={168},'ordered basis multiplicity')
    failures=sum(5 in c for c in fields)
    require(ending==24*failures and failures>0,'ordered bases ending at five')
    require((6*4*4)*640==24*4**2*80*2,'constant for the obstruction at five')
    return dict(cutoff=(16*y)**4,bases=rows,fields=len(fields),containing_five=failures,
                ending_five=ending)




def halves():
    # Direct group-law checks in two quadratic residue extensions.
    result=[]
    for p in (7,11):
        pari(f'a=ffgen({p}^2);E=ellinit([0,15,0,45,0],a);'
             f'elts=vector({p*p},i,(i-1)%{p}+a*((i-1)\\{p}));'
             'pts=List([[0]]);')
        pari('for(i=1,#elts,for(j=1,#elts,if(ellisoncurve(E,[elts[i],elts[j]]),'
             'listput(pts,[elts[i],elts[j]]))));')
        pari(f'basept=q->(#q==1 || (q[1]^{p}==q[1] && q[2]^{p}==q[2]));')
        pari('bpts=select(basept,Vec(pts));'
             'twice=q->elladd(E,q,q);')
        pari('reps=List(); db=Set(apply(twice,bpts));')
        pari('for(i=1,#bpts,if(!sum(j=1,#reps,setsearch(db,ellsub(E,bpts[i],reps[j]))>0),'
             'listput(reps,bpts[i])));')
        pari('hh=0; testCount=0;'
             'for(i=1,#pts,P=pts[i];if(!basept(P)&&basept(twice(P)),'
             'hh++; hits=0;for(j=1,#reps,for(k=1,#bpts,'
             'if(elladd(E,reps[j],twice(bpts[k]))==twice(P),'
             'Q=ellsub(E,P,bpts[k]);'
             'if(twice(Q)!=reps[j]||basept(Q),error("translation"));'
             'hits++;testCount++)));if(!hits,error("missing half"))));')
        pari('for(i=1,#reps,if(sum(j=1,#pts,twice(pts[j])==reps[i])>4,error("fiber")));')
        row=list(map(int,pari('[#pts,#bpts,#db,#reps,hh,testCount]')))
        require(row[:2]==([60,10] if p==7 else [128,8]),'residue points')
        require(row[2]*row[3]==row[1] and row[4]>0 and row[5]==row[3]*row[4],
                'coset representatives and translations')
        result.append([p,*row])
    return result



def last_step():
    # Full primitive pairs rather than the two charts of the Lean check.
    sq={x*x%32 for x in range(32)}
    tested=0
    for t in (3,7):
        c=45*pow(t,-1,32)
        for u,v in product(range(32),repeat=2):
            if (u|v)&1:
                N=(t*u**4-30*u*u*v*v+c*v**4)%32
                require(N not in sq and (not u&v&1 or N==20),'dyadic obstruction')
                tested+=1
    # z^2 is the X-coordinate of the point on the quotient.
    vals=pari('pol=x^4-29*x^2+16;z=Mod(x,pol);X=z^2;A=2*X-29;'
              'B=z+4/z;C=z-4/z;U=(X-15-4/z)/2;W=z*U;'
              'E=ellinit([0,15,0,45,0]);J=ellinit([0,-30,0,45,0]);'
              '[polisirreducible(pol),A^2==777,B^2==37,C^2==21,'
              'X==37*((1+A/37)/2)^2,ellisoncurve(J,[X,-4]),'
              'ellisoncurve(E,[U,W]),U!=0,U+15+45/U==X,'
              'z*(U-45/U)==-4]')
    require(list(map(int,vals))==[1]*10,'lift over the biquadratic field')
    ps=[p for p in range(38,2500) if p%40==3 and prime(p)]
    extra=[p for p in range(17,300) if p%40==17 and prime(p)][:3]
    families=0
    for p in ps:
        for j in range(len(extra)+1):
            cols=[-2,p,37,777,*extra[:j]]
            V=set(classes(cols))
            Y={d for d in V if bits(d,2)==0}
            Yplus={d for d in V if bits(d,2) in (0,4)}
            require(len(V)==2**(4+j) and 5 not in V and 777 in Y,'independence')
            require(37 in Yplus-Y and len(Y)*8==len(V)==len(Yplus)*4,'last step')
            require(all(supported(d) and not psi(d) and (root(d)==-1)==(d in Y)
                        for d in V),'minimum')
            families+=1
    return dict(primitive=tested,identities=len(vals),families=families,
                primes=ps,appended=extra)


def sharpness():
    # A prescribed basis element is 5. In the local group its index is 4.
    # Test the dyadic matrix count independently by enumerating columns.
    matrices=[]
    for n in range(3,8):
        ordered=0
        for cols in product(range(8),repeat=n-1):
            # Modulo the class of 5, two distinct nonzero columns suffice.
            ordered+=len({c&3 for c in cols}-{0})>=2
        z=2**(n-1)-1
        require(ordered==z*(z-1)*2**(n-1),'last column fixed at five')
        require((2**n-1)-z==2*2**(n-2),'exponent difference')
        matrices.append([n,ordered,2**(n-2)])
    reps=classes((-2,5,3,7,13,17))
    local=[bits(t,2) for t in reps]
    require(local[2]==4 and all(supported(t) and not psi(t) for t in reps),'ambient space')
    ok=Counter()
    bad=Counter()
    descents=set()
    for V in subspaces(6):
        if len({local[x] for x in V})<8:
            continue
        require(sum(root(reps[x])==-1 for x in V)*8==len(V),'negative characters')
        ok[len(V)]+=1
        if 2 not in V:
            continue
        bad[len(V)]+=1
        # For this obstruction the new point can be a two-torsion point.
        # Enumerate all involutions fixing the kernel and acting on sqrt(5).
        for char in range(4,8):
            U=tuple(x for x in V if not character(local[x],char))
            require(len(U)*2==len(V) and 2 not in U,'quadratic step')
            require(set(U)|{x^2 for x in U}==set(V),'adjoin torsion field')
            require(all(x in U for x in V if local[x]==0),'rank support stays below')
            require(U not in descents,'distinct smaller fields')
            descents.add(U)
            for p in (3,7,13,17):
                require(any(reps[x]%p==0 for x in U)==any(reps[x]%p==0 for x in V),
                        'inert support')
    require(len(descents)==4*sum(bad.values()) and set(bad)=={8,16,32,64},'count from below')
    return dict(matrices=matrices,minimizers=dict(ok),with_five=dict(bad),smaller=len(descents))


def points():
    witnesses=[
        (1,-9,9,1),(65,-441,4473,1),(105,-1125,3375,1),
        (185,-795747681,3347750099403,641),(273,-2099601,1091701233,41),
        (481,-253669329,228827079261,221),(777,-3969,115101,1),
        (50505,-270372249,1650732386499,25)]
    v=classes((-2,3,7,65,105,185))
    w=classes((65,105,185))
    require(len(set(v))==64 and 5 in v and 5 not in w,'two-torsion')
    require(all(supported(d) and not psi(d) for d in v),'support')
    require(set(w)=={d for d in v if root(d)==-1}=={p[0] for p in witnesses},'kernel')
    for d,x,y,z in witnesses:
        require(y!=0 and z>0 and x**3+15*d*x*x*z*z+45*d*d*x*z**4==y*y,('integral identity',d))
        t=pari(f'P=ellinit([0,{15*d},0,{45*d*d},0]);'
               f'ellisoncurve(P,[{x}/{z**2},{y}/{z**3}])')
        require(int(t)==1,('PARI point check',d))
        require(int(pari('elltors(P)[1]'))==2,('rational torsion',d))
    return dict(classes=len(v),witnesses=witnesses)


def run():
    return dict(residue_tests=anisotropic(3000),local_descent=local_test(),twists=twists(2400),
                geometry=geometry(),fourier=character_gap(),octic=octic(510),points=points(),
                sharpness=sharpness(),halves=halves(),last_step=last_step())


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
