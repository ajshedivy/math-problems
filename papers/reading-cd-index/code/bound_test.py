"""Separate test (shares no code with check_reading.py).
Elements of a Coxeter group are permutations / canonical exact matrices; Bruhat order is generated from the
deletion property on canonical elements; cd-indices are obtained by solving a linear recursion on the ab-index.
The two polytope bounds are computed from h-vectors, not from face lattices."""
import sys, random, itertools
from itertools import combinations
from math import comb
from functools import lru_cache
# ---------- cd-index of a graded poset given by levels and order ideals ----------
def abindex(levels, below):
    """levels[1..d] lists of elements, below[y] = set of elements < y. dict: ab-word -> h_S"""
    d=len(levels)-2
    f={}
    def rec(mask,cur,i):
        # cur: dict element->number of chains with rank set mask ending there ; next rank considered i
        f[mask]=sum(cur.values()) if cur is not None else 1
        for j in range(i,d+1):
            if cur is None: nx={y:1 for y in levels[j]}
            else:
                nx={}
                for y in levels[j]:
                    b=below[y]; t=0
                    if len(b)<len(cur):
                        for x in b:
                            if x in cur: t+=cur[x]
                    else:
                        for x in cur:
                            if x in b: t+=cur[x]
                    nx[y]=t
            rec(mask|1<<(j-1),nx,j+1)
    rec(0,None,1)
    h=dict(f)                               # Moebius transform
    for i in range(d):
        for S in h:
            if S>>i&1: h[S]-=h[S^(1<<i)]
    return {''.join('b' if S>>i&1 else 'a' for i in range(d)):h[S] for S in h}
def cd(P,d):
    if d==0: return {'':P['']}
    if d==1:
        assert P['a']==P['b']; return {'c':P['a']}
    A={};B={}
    for w in P:
        if w[0]==w[1]:
            x=w[1:]; A[x]=P[w]
    for y in {w[2:] for w in P}:
        B[y]=P['ab'+y]-A['b'+y]
        assert P['ba'+y]==A['a'+y]+B[y]
    r={'c'+w:c for w,c in cd(A,d-1).items()}
    for w,c in cd(B,d-2).items(): r['d'+w]=c
    return r
# ---------- dual of a simplicial (d-1)-sphere with given h-vector ----------
def dual_simplicial_cd(h):
    """flag numbers of a simplicial Eulerian poset are determined by f_i : f_S = f_{max S} * multinomial"""
    d=len(h)-1
    f=[sum(comb(d-i,j-i)*h[i] for i in range(j+1)) for j in range(d+1)]  # f[j]= faces with j vertices
    F={}
    for S in range(1<<d):
        R=[i+1 for i in range(d) if S>>i&1]
        if not R: F[S]=1; continue
        t=f[R[-1]]
        for a,b in zip(R,R[1:]): t*=comb(b,a)
        F[S]=t
    H=dict(F)
    for i in range(d):
        for S in H:
            if S>>i&1: H[S]-=H[S^(1<<i)]
    P={''.join('b' if S>>i&1 else 'a' for i in range(d)):H[S] for S in H}
    return {w[::-1]:c for w,c in cd(P,d).items()}
@lru_cache(None)
def stacked(d,n): return dual_simplicial_cd([1]+[n-d]*(d-1)+[1])
@lru_cache(None)
def cyclic(d,n): return dual_simplicial_cd([comb(n-d-1+min(i,d-i),min(i,d-i)) for i in range(d+1)])
# ---------- Coxeter groups ----------
class Cox:
    """matrices of the reflection representation, exact integers, bonds 2,3,4,6,0 (infinity)"""
    def __init__(s,n,m):
        s.n=n
        A=[[2 if i==j else 0 for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i+1,n):
                p=m.get((i,j),2)
                A[i][j],A[j][i]={2:(0,0),3:(-1,-1),4:(-1,-2),6:(-1,-3),0:(-2,-2)}[p]
        s.A=A; s.e=tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
    # store X as tuple of images X(alpha_j)
    def rmul(s,X,i):  # X s_i : alpha_j -> X(alpha_j)-A_ij X(alpha_i)
        a=X[i]
        return tuple(tuple(p-s.A[i][j]*q for p,q in zip(X[j],a)) if s.A[i][j] else X[j] for j in range(s.n))
    def desc(s,X,i): return min(X[i])<0
class Order:
    """lower Bruhat ideals via lifting: if xs<x then [e,x]=[e,xs] u [e,xs]s"""
    def __init__(s,G): s.G=G; s.I={G.e:frozenset([G.e])}; s.L={G.e:0}
    def ideal(s,X):
        if X in s.I: return s.I[X]
        i=next(i for i in range(s.G.n) if s.G.desc(X,i)); Y=s.G.rmul(X,i)
        J=s.ideal(Y); s.L[X]=s.L[Y]+1
        r=frozenset(J|{s.G.rmul(y,i) for y in J}); s.I[X]=r
        return r
    def interval(s,U,V):
        J=s.ideal(V)
        if U not in J: return None
        el=[x for x in J if U in s.ideal(x)]
        k,l=s.L[U],s.L[V]
        lev=[[] for _ in range(l-k+1)]
        for x in el: lev[s.L[x]-k].append(x)
        return lev
    def word(s,w):
        X=s.G.e
        for i in w: X=s.G.rmul(X,i)
        s.ideal(X); return X
    def cdindex(s,U,V):
        lev=s.interval(U,V); d=len(lev)-2
        E=set().union(*map(set,lev))
        bel={y:(s.ideal(y)&E)-{y} for y in E}
        return cd(abindex(lev,bel),d),[len(a) for a in lev]
def compare(O,U,V):
    c,r=O.cdindex(U,V); k,l=O.L[U],O.L[V]; d=l-k-1
    C=cyclic(d,l); S=stacked(d,l)
    assert set(c)==set(C)==set(S) and min(c.values())>=0
    return c,r,[w for w in c if c[w]>C[w]],[w for w in c if c[w]>S[w]],c==C
def univ(n): return {(i,j):0 for i in range(n) for j in range(i+1,n)}
