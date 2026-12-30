#!/usr/bin/env python3
"""Exact covering-design checker. usage: check_cover.py FILE v k t [expected_blocks]
Method A: walk every t-subset of 1..v; intersect per-point block-incidence bitmasks.
Method B: walk every block, collect its t-subsets in a set, compare with C(v,t).
Both must agree. Exit 0 only if everything holds."""
import sys
from itertools import combinations
from math import comb
def parse(text):
    return [[int(x) for x in l.split()] for l in text.splitlines() if l.strip()]
def check(B, v, k, t, b=None):
    err=[]
    if b is not None and len(B)!=b: err.append(f"block count {len(B)} != {b}")
    for i,x in enumerate(B):
        if len(x)!=k or len(set(x))!=k: err.append(f"block {i+1} does not have {k} distinct points")
        if any(p<1 or p>v for p in x): err.append(f"block {i+1} has a point outside 1..{v}")
    inc=[0]*(v+1)
    for i,x in enumerate(B):
        for p in x:
            if 1<=p<=v: inc[p]|=1<<i
    hist={}; missA=0; first=None
    for T in combinations(range(1,v+1),t):
        m=-1
        for p in T: m&=inc[p]
        c=m.bit_count(); hist[c]=hist.get(c,0)+1
        if not c:
            missA+=1; first=first or T
    seen=set()
    for x in B: seen.update(combinations(sorted(set(p for p in x if 1<=p<=v)),t))
    missB=comb(v,t)-len(seen)
    assert missA==missB, "METHODS DISAGREE"
    if missA: err.append(f"{missA} of {comb(v,t)} {t}-subsets uncovered, first {first}")
    dup=len(B)-len({frozenset(x) for x in B})
    return err, dict(blocks=len(B),distinct=len(B)-dup,subsets=comb(v,t),uncovered=missA,
                     points_used=len({p for x in B for p in x}),multiplicity=dict(sorted(hist.items())))
if __name__=="__main__":
    v,k,t=map(int,sys.argv[2:5]); b=int(sys.argv[5]) if len(sys.argv)>5 else None
    e,i=check(parse(open(sys.argv[1]).read()),v,k,t,b)
    print(i); print("VALID" if not e else "INVALID: "+"; ".join(e[:5])); sys.exit(bool(e))
