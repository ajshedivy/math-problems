# Exact (Fraction) finite checks for Conjectures 4.4 and 5.7 of arXiv:0709.1615. Uses only facet lists.
import itertools
from fractions import Fraction
def rref(M):
    M=[[Fraction(x) for x in r] for r in M];r=0
    for c in range(len(M[0]) if M else 0):
        p=next((i for i in range(r,len(M)) if M[i][c]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r];q=M[r][c];M[r]=[x/q for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]: f=M[i][c];M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        r+=1
    return M[:r]
def faces(n,F):
    L={frozenset(range(n))}|set(F)
    while True:
        N={a&f for a in L for f in F}-L
        if not N: return L
        L|=N
def null(M,m):
    R=rref(M);piv=[next(i for i,x in enumerate(r) if x) for r in R];free=[i for i in range(m) if i not in piv];out=[]
    for f in free:
        v=[Fraction(0)]*m;v[f]=Fraction(1)
        for r,p in zip(R,piv): v[p]=-r[f]
        out.append(v)
    return out
def facets_of_space(U,n):   # U: basis (d+1 functions on n vertices, containing 1 in its span)
    k=len(U);pts=[[U[i][v] for i in range(k)] for v in range(n)];F=set()
    for S in itertools.combinations(range(n),k-1):
        N=null([pts[s] for s in S],k)
        if len(N)!=1: continue
        f=[sum(a*b for a,b in zip(N[0],p)) for p in pts]
        if all(x>=0 for x in f) or all(x<=0 for x in f): F.add(frozenset(v for v in range(n) if f[v]==0))
    return F
def analyse(name,n,F,d,full=True):
    F={frozenset(f) for f in F};L=faces(n,F);V=frozenset(range(n))
    pairs=sorted([sorted(a) for a in L if a and a!=V and V-a in L and 0 in a])
    edges=[e for e in itertools.combinations(range(n),2) if frozenset(e) in L]
    need=[(x,y,z) for y,z in edges for x in range(n) if x not in (y,z)]
    sep=lambda a,t:(t[1] in a)==(t[2] in a)!=(t[0] in a)
    bad=[t for t in need if not any(sep(a,t) for a in pairs)]
    print(f'{name}: complementary face pairs {len(pairs)}; triples (x; edge yz) that no pair separates: {len(bad)} {bad[:3]}')
    if len(pairs)<12: print('   pairs (part containing vertex 0):',pairs)
    if not full: return bad
    seen=set();good=tot=0;one=[1]*n;vec=[[int(v in a) for v in range(n)] for a in pairs]
    for S in itertools.combinations(range(len(pairs)),d):
        U=rref([one]+[vec[i] for i in S])
        if len(U)<d+1: continue
        key=tuple(map(tuple,U))
        if key in seen: continue
        seen.add(key)
        used=[pairs[i] for i in range(len(pairs)) if len(rref(U+[vec[i]]))==d+1]
        ok=all(any(sep(a,t) for a in used) for t in need)
        if not ok and tot>=0 and len(pairs)>14: continue     # only care about spaces passing the edge condition
        if facets_of_space(U,n)==F: tot+=1;good+=ok
    print('   spaces of 2-level functions giving this face lattice'+(' (and passing)' if len(pairs)>14 else '')+f': {tot}; passing the edge condition: {good}')
    return good
def wedge(n,F,Fp):   # combinatorial wedge over the face Fp; copies of v not in Fp: v (bottom), new label (top)
    Fp=frozenset(Fp);out=[v for v in range(n) if v not in Fp];up={v:v for v in Fp};up.update({v:n+i for i,v in enumerate(out)})
    G=[frozenset(range(n)),frozenset(up.values())]
    for f in F:
        if Fp==frozenset(f): continue      # the facet itself is absorbed when Fp is a facet
        G.append(frozenset(f)|frozenset(up[v] for v in f))
    return n+len(out),G
Q1=[[0,1,2,3,4],[1,2,3,4,5],[0,1,2,5],[1,3,5,6],[0,1,3,6],[0,1,5,6],[0,2,5,6],[2,4,5,6],[0,2,4,6],[3,4,5,6],[0,3,4,6]]
Q2=[[0,1,2,3,4,5],[2,4,5,6],[1,3,5,6],[1,2,5,6],[0,1,2,6],[0,1,3,7],[0,1,6,7],[0,2,6,7],[0,2,4,7],[0,3,4,7],[2,4,6,7],[1,3,6,7],[3,5,6,7],[4,5,6,7],[3,4,5,7]]
Q1b=[[0,1,2,3,4],[0,1,2,5],[0,1,3,5],[0,2,3,6],[0,2,5,6],[0,3,5,6],[1,2,4,5],[1,3,4,5],[2,3,4,6],[2,4,5,6],[3,4,5,6]]
if __name__=='__main__':
    print('--- Conjecture 4.4');assert analyse('Q1',7,Q1,4)==0;assert analyse('Q2',8,Q2,4)==0
    assert analyse('other 0/1-type with f-vector (7,19,23,11)',7,Q1b,4)==0
    print('--- controls: realisable types must pass')
    B3=[frozenset(range(6))-{a,b} for a in (0,1,2) for b in (3,4,5)]     # Birkhoff polytope B_3, even 0,1,2 / odd 3,4,5
    assert analyse('B_3',6,B3,4)>0
    octa=[[a,b,c] for a in(0,3) for b in(1,4) for c in(2,5)]
    assert analyse('octahedron',6,octa,3)>0
    n,W=wedge(6,octa,[0,1,2]);assert analyse('wedge(octahedron, facet)',n,W,4)>0
    print('--- Conjecture 5.7, F = B_3, F\' = {0,1,3}')
    L=faces(6,B3);assert frozenset([0,1,3]) in L and frozenset([2,4,5]) in L;print("F' and its complement are both faces of B_3")
    n,W=wedge(6,B3,[0,1,3]);print('wedge: vertices',n,'facets',len(W));assert analyse('wedge(B_3, F\')',n,W,5)==0
