from bound_test import *
import time
from math import comb
# intermediate step: cd-index of the boundary of the subword complex lies between interval and cyclic bound
random.seed(int(sys.argv[1])); T=float(sys.argv[2]); N=strict=0;t0=time.time()
while time.time()-t0<T:
    n=random.randint(2,5); pool=random.choice([[0],[0,0,2],[2,3,4,6,0],[2,3,3]])
    m={(i,j):random.choice(pool) for i in range(n) for j in range(i+1,n)}
    O=Order(Cox(n,m)); X=O.G.e; w=[]; L=random.randint(4,9)
    for _ in range(60):
        if len(w)==L: break
        i=random.randrange(n)
        if not O.G.desc(X,i): X=O.G.rmul(X,i); w.append(i)
    l=len(w)
    if l<4: continue
    dem={}
    for mask in range(1<<l):                       # mask = deleted positions
        Y=O.G.e
        for p in range(l):
            if not mask>>p&1 and not O.G.desc(Y,w[p]): Y=O.G.rmul(Y,w[p])
        O.ideal(Y); dem[mask]=Y
    J=list(O.ideal(X)); [O.ideal(x) for x in J]
    for U in random.sample(J,min(6,len(J))):
        k=O.L[U]; d=l-k-1
        if d<2: continue
        D=[F for F in dem if U in O.ideal(dem[F])]; B=[F for F in D if dem[F]!=U]
        sD=set(D)
        # fibres of phi: ideal over x is D(x), pure of dim l-l(x)-1, boundary = ridges in exactly one facet
        for x in random.sample(J,min(4,len(J))):
            if U not in O.ideal(x) or x==U: continue
            Dx={F for F in B if x in O.ideal(dem[F])}; r=l-O.L[x]
            assert max(bin(F).count('1') for F in Dx)==r
            for F in Dx:
                if bin(F).count('1')==r-1:
                    c=sum(1 for p in range(l) if not F>>p&1 and F|1<<p in Dx)
                    assert c==(1 if dem[F]!=x else 2)
            assert {dem[F]==x or x in O.ideal(dem[F]) for F in Dx}=={True}
        assert {dem[F] for F in B}=={x for x in J if U in O.ideal(x) and x!=U}   # surjective
        f=[0]*(d+1)
        for F in B: f[bin(F).count('1')]+=1
        h=[sum((-1)**(j-i)*comb(d-i,j-i)*f[i] for i in range(j+1)) for j in range(d+1)]
        assert h==h[::-1] and h[0]==1
        up=dual_simplicial_cd(h); c,_=O.cdindex(U,X); C=cyclic(d,l)
        assert all(c[q]<=up[q]<=C[q] for q in c); N+=1; strict+=(c!=up)
print('seed',sys.argv[1],'intervals',N,'with strict first inequality',strict,'all assertions held')
