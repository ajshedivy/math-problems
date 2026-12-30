# Lean's WedgeFace vs an actual geometric wedge {(x,t): x in F, 0<=t<=h(x)} computed by convex hull; and vs the facet list wedgeB3.
import itertools as it, numpy as np
from scipy.spatial import ConvexHull
def facets(P):
    P=np.array(P,float); H=ConvexHull(P); return {frozenset(np.nonzero(abs(P@q[:-1]+q[-1])<1e-8)[0].tolist()) for q in H.equations}
def faces(F,n):
    L={frozenset(range(n)),frozenset()}|set(F)
    while True:
        N={a&f for a in L for f in F}-L
        if not N: return L
        L|=N
def coords(M):
    M=np.array(M,float); M=M-M[0]; u,s,vt=np.linalg.svd(M,full_matrices=False); r=(s>1e-9).sum(); return M@vt[:r].T
perms=[(0,1,2),(1,2,0),(1,0,2),(0,2,1),(2,1,0),(2,0,1)]   # the order of b3 in Wedge57.lean
B3=coords([[int(p[i]==j) for i in range(3) for j in range(3)] for p in perms])
polys={"B3":B3,"square":np.array([[0,0],[1,0],[0,1],[1,1.]]),"cube":np.array(list(it.product((0,1),repeat=3)),float),
 "octahedron":np.array([[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1.]]),"pyramid":np.array([[0,0,0],[1,0,0],[0,1,0],[1,1,0],[.5,.5,1]])}
for nm,P in polys.items():
    n=len(P); FF=facets(P); L=faces(FF,n); k=0
    for Fp in L:
        if len(Fp)==n: continue
        # h>=0 affine, zero exactly on F' : sum of facet functionals through F' (or 1 when F' is empty)
        H=ConvexHull(P); qs={tuple(np.round(q,9)) for q in H.equations}
        h=np.zeros(n)
        for q in qs:
            v=-(P@np.array(q[:-1])+q[-1])
            if all(abs(v[a])<1e-7 for a in Fp): h+=v
        if not Fp: h=np.ones(n)
        assert all((abs(h[a])<1e-7)==(a in Fp) for a in range(n))
        V=[(a,0) for a in range(n)]+[(a,1) for a in range(n) if a not in Fp]
        W=faces(facets([list(P[a])+[b*h[a]] for a,b in V]),len(V))
        lean=set()
        for E in L:
            lean|={frozenset(i for i,(a,b) in enumerate(V) if a in E and b==0),frozenset(i for i,(a,b) in enumerate(V) if a in E and (b==1 or a in Fp)),frozenset(i for i,(a,b) in enumerate(V) if a in E)}
        assert lean==W,(nm,Fp); k+=1
        if nm=="B3" and Fp==frozenset({0,1,2}):
            LB=[{1,5,3,4},{1,5,2,4},{1,5,2,3},{0,5,3,4},{0,5,2,4},{0,5,2,3},{0,1,3,4},{0,1,2,4},{0,1,2,3}]
            assert {frozenset(x) for x in LB}==FF
            down=[0,1,2,3,4,5,3,4,5]; lst=[{0,1,2,3,4,5},{0,1,2,6,7,8}]+[{v for v in range(9) if down[v] in e} for e in LB]
            assert [a for a,b in V]==down and faces({frozenset(x) for x in lst},9)==W; print("wedgeB3 list = geometric wedge of B3 over {0,1,2}")
    print(nm,"faces F' tested",k,"Lean WedgeFace = geometric wedge")
