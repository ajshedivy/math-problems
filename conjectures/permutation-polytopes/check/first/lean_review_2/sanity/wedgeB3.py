# 5.7 "if": can wedge(B3,F') have 0/1-coordinate realisation with every edge/vertex pair separated? Own search over spaces.
import itertools as it, sys
from fractions import Fraction as Fr
def lat(F):
    L=set(F)
    while True:
        N={a&f for a in L for f in F}-L
        if not N: return L
        L|=N
def wedge(n,F,Fp):
    out=[v for v in range(n) if v not in Fp]; up={v:v for v in Fp}; up.update({v:n+i for i,v in enumerate(out)})
    W={frozenset(range(n)),frozenset(up.values())}|{f|frozenset(up[v] for v in f) for f in F if f!=Fp}
    return n+len(out),W
class Sp: # echelon space
    def __init__(s,rows=()): s.r=dict(rows)
    def red(s,v):
        v=list(v)
        for p in sorted(s.r):
            if v[p]: c=v[p]; v=[a-c*b for a,b in zip(v,s.r[p])]
        return v
    def add(s,v):
        v=s.red(v); p=next((i for i,x in enumerate(v) if x),None)
        if p is None: return s
        t=Sp(s.r); t.r[p]=[Fr(x)/v[p] for x in v]; return t
def test(name,n,W,d):
    L=lat(W); V=frozenset(range(n)); S=[a for a in L if a and a!=V and V-a in L and 0 in a]
    E=[a for a in L if len(a)==2]; trip=[(e,x) for e in E for x in V-e]
    vec=[[int(v in a) for v in range(n)] for a in S]
    sep=[{i for i,a in enumerate(S) if (x in a)!=(min(e) in a) and (min(e) in a)==(max(e) in a)} for e,x in trip]
    sols=set(); nodes=0; seen=set()
    fac=[sorted(f) for f in W]
    def rk_on(sp,f):
        t=Sp()
        for r in sp.r.values(): t=t.add([r[v] for v in f])
        return len(t.r)
    def dfs(sp):
        nonlocal nodes
        full=frozenset(i for i,v in enumerate(vec) if not any(sp.red(v)))
        if full in seen: return
        seen.add(full); nodes+=1
        if len(sp.r)>d+1: return
        if any(rk_on(sp,f)>d for f in fac): return     # each facet must stay in a hyperplane
        un=[s for s in sep if not s&full]
        if len(sp.r)==d+1:
            if not un and all(rk_on(sp,f)==d for f in fac): sols.add(full)
            return
        if un:
            s=min(un,key=len)
            for i in s: dfs(sp.add(vec[i]))     # some separating split must be in the space
        else:
            for i in range(len(vec)):
                if i not in full: dfs(sp.add(vec[i]))
    dfs(Sp().add([1]*n)); print(f"{name}: vertices {n} facets {len(W)} splittings {len(S)} nodes {nodes} -> candidate realisations {len(sols)}"); return len(sols)
B3=[frozenset(range(6))-{a,b} for a in(0,1,2) for b in(3,4,5)]
octa=[frozenset(x) for x in it.product((0,3),(1,4),(2,5))]
L=lat(B3); Fp=frozenset({0,1,3}); assert Fp in L and frozenset(range(6))-Fp in L
test("wedge(B3,{a1,a2,b3})",*wedge(6,B3,Fp),5)
for name,F in(("vertex",{0}),("edge a1a2",{0,1}),("edge a1b1",{0,3}),("facet",{0,1,3,4})):
    F=frozenset(F); assert F in L; print("complement a face:",frozenset(range(6))-F in L,end="  "); test(f"wedge(B3,{name})",*wedge(6,B3,F),5)
test("control B3",6,set(B3),4); test("control wedge(octahedron,facet)",*wedge(6,octa,frozenset({0,1,2})),4)
