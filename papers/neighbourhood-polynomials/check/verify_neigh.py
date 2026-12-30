"""Second, independently written check for the paper on roots of neighbourhood polynomials.
Part 1 counts, for every subset U of V(G), whether U has a common neighbour (straight from the definition)
or, for larger graphs, collects the distinct subsets of all neighbourhoods; compares with the closed formulas.
Part 2 checks N(G+H) = N(G)+N(H)-1 on random graphs.
Part 3 takes disjoint unions of few kinds of graphs and proves, by the bound
   (distance from z to the nearest root of P) <= deg(P)*|P(z)/P'(z)|,
evaluated exactly over Q(i), that the union has a root close to a chosen point.
Only the Python standard library is used."""
import itertools, random
from fractions import Fraction as Fr
from math import comb

def trim(c):
    while c and c[-1]==0: c=c[:-1]
    return list(c)
def by_definition(n,E):
    nb=[0]*n
    for a,b in E: nb[a]|=1<<b; nb[b]|=1<<a
    c=[0]*(n+1)
    for U in range(1<<n):
        if U==0 or any(U&~m==0 for m in nb): c[bin(U).count('1')]+=1
    return trim(c)
def by_faces(n,E):
    nb=[[] for _ in range(n)]
    for a,b in E: nb[a].append(b); nb[b].append(a)
    F={frozenset()}
    for L in nb:
        for j in range(1,len(L)+1): F.update(map(frozenset,itertools.combinations(L,j)))
    c=[0]*(n+1)
    for f in F: c[len(f)]+=1
    return trim(c)
def padd(*ps):
    r=[0]*max(map(len,ps))
    for p in ps:
        for i,a in enumerate(p): r[i]+=a
    return trim(r)
def sm(a,p): return [a*c for c in p]
def yp(m): return [comb(m,i) for i in range(m+1)]
K2=[1,2]; P3=[1,3,1]
def star(d): return padd(yp(d),[0,1])
def H(p):
    d=p+1; h=2*(p*p+p+1); return padd([1,h],sm(h,yp(d)),[-h,-h*d])
def G(k): return padd([1,3*k,3*k*k,k**3],sm(3*k,yp(k*k)),[-3*k],sm(-3*k*k,yp(k)),[3*k*k],[0,k**3])
def Hgraph(p):
    pts=[(1,a,b) for a in range(p) for b in range(p)]+[(0,1,a) for a in range(p)]+[(0,0,1)]
    m=len(pts)
    return 2*m,[(i,m+j) for i,u in enumerate(pts) for j,v in enumerate(pts) if sum(s*t for s,t in zip(u,v))%p==0]
def Ggraph(k):
    W=list(itertools.product(range(k),repeat=3))
    return 3*k+k**3,[(k*i+w[i],3*k+j) for j,w in enumerate(W) for i in range(3)]

def part1():
    assert by_definition(2,[(0,1)])==K2 and by_definition(3,[(0,1),(1,2)])==P3
    for d in range(1,10): assert by_definition(d+1,[(0,i+1) for i in range(d)])==star(d)
    for k in (1,2): assert by_definition(*Ggraph(k))==G(k)
    assert by_definition(*Hgraph(2))==H(2)
    for k in (1,2,3): assert by_faces(*Ggraph(k))==G(k)
    for p in (2,3,5,7): assert by_faces(*Hgraph(p))==H(p)
    print('part 1: all formulas agree with the definition')
def part2(T=200):
    for _ in range(T):
        def rg():
            n=random.randint(1,5); return n,[e for e in itertools.combinations(range(n),2) if random.random()<.5]
        (n,E),(m,F)=rg(),rg()
        assert by_definition(n+m,E+[(a+n,b+n) for a,b in F])==padd(by_definition(n,E),by_definition(m,F),[-1])
    print('part 2: union rule holds on',T,'random pairs')

def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def ev(p,z):
    r=(Fr(0),Fr(0))
    for c in reversed(p): r=mul(r,z); r=(r[0]+c,r[1])
    return r
def n2(a): return a[0]*a[0]+a[1]*a[1]
def certificate(P,z):
    "exact upper bound for the square of the distance from z to the nearest root of P"
    d=len(P)-1; dP=[i*c for i,c in enumerate(P)][1:]
    return d*d*n2(ev(P,z))/n2(ev(dP,z))
def order(name):
    if name[0]=='S': return int(name[1:])+1
    return {'K2':2,'P3':3}.get(name) or (2*(int(name[1:])**2+int(name[1:])+1) if name[0]=='H' else 3*int(name[1:])+int(name[1:])**3)
def part3():
    fam={'K2':K2,'P3':P3}
    for p in (2,3,5,7,11,13): fam['H%d'%p]=H(p)
    for k in (2,3,4,5,6,8): fam['G%d'%k]=G(k)
    pts=[(Fr(-1),Fr(1,2)),(Fr(-1),Fr(1,10)),(Fr(-1,2),Fr(1,2)),(Fr(-3,2),Fr(1,2)),(Fr(-1),Fr(9,10)),(Fr(-1,10),Fr(1,10)),(Fr(-19,10),Fr(1,10))]
    fam_in,stars=fam,{'S%d'%d:star(d) for d in range(1,13)}          # S_d = K_{1,d}
    for z in pts+[(Fr(1),Fr(1)),(Fr(-2),Fr(1)),(Fr(-1),Fr(3,2))]:
        fam=fam_in if (1+z[0])**2+z[1]**2<1 else stars               # discs |x+1|<1 and the outside
        val={}
        for g,p in fam.items():
            a=ev(p,z); a=(a[0]-1,a[1]); s=n2(z); val[g]=tuple(t/s for t in mul(a,(z[0],-z[1])))   # e_G(z)
        cr=lambda u,v:u[0]*v[1]-u[1]*v[0]
        best=None
        for t in itertools.combinations(fam,3):
            a,b,c=(val[g] for g in t); w=[cr(b,c),cr(c,a),cr(a,b)]
            if not(all(x>0 for x in w) or all(x<0 for x in w)): continue
            w=[abs(x) for x in w]
            for s in (10,100,1000,10**4,10**5,10**6,10**7,10**8):
                m=[max(1,round(x/max(w)*s)) for x in w]
                P=padd([1-sum(m)],*[sm(mi,fam[g]) for mi,g in zip(m,t)])
                r=certificate(P,z)
                if r<Fr(1,1000)**2:
                    nv=sum(mi*order(g) for mi,g in zip(m,t))
                    if best is None or nv<best[0]: best=(nv,m,t,float(r)**.5)
                    break
        assert best
        print('part 3: x0 = %s + %s i : '%z,' + '.join('%d %s'%x for x in zip(best[1],best[2])),'| vertices',best[0],'| a root within %.1e'%best[3])
if __name__=='__main__':
    random.seed(7); part1(); part2(); part3()
