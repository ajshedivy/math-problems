#!/usr/bin/env python3
"""Exact checker for a (v,k,t) covering. Shares no code with the search.
usage: verify.py v k t file   (one block per line, points 1..v)
Method: recursion over point prefixes with big-integer block sets. For each (t-1)-prefix, the
points jointly covered with it are the OR of the blocks holding the prefix. Every t-set is examined."""
import sys
def main():
    v,k,t=map(int,sys.argv[1:4]); blocks=[]
    for ln in open(sys.argv[4]):
        p=ln.split()
        if not p: continue
        s=set(map(int,p))
        assert len(p)==k and len(s)==k and min(s)>=1 and max(s)<=v, "bad block "+ln
        blocks.append(sum(1<<x for x in s))
    assert len(set(blocks))==len(blocks),"duplicate block"
    checked=0; missing=0
    def rec(lst,start,depth):
        nonlocal checked,missing
        if depth==t-1:
            u=0
            for b in lst: u|=b
            need=((1<<(v+1))-1)>>start<<start
            checked+=need.bit_count(); missing+=(need&~u).bit_count(); return
        for x in range(start,v-(t-depth)+2):
            bit=1<<x; rec([b for b in lst if b&bit],x+1,depth+1)
    rec(blocks,1,0)
    from math import comb
    assert checked==comb(v,t),(checked,comb(v,t))
    print("blocks",len(blocks),"t-sets",checked,"uncovered",missing,"VALID" if missing==0 else "INVALID")
    return missing!=0
sys.exit(main())
