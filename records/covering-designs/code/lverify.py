#!/usr/bin/env python3
"""Exact checker for a (v,k,t,m) lottery covering: every m-subset meets some block in >= t points.
usage: lverify.py v k t m file. Shares no code with the search.
Depth-first over m-subsets; H[j] = big-int set of blocks holding at least j of the chosen points."""
import sys
from math import comb
def main():
    v,k,t,m=map(int,sys.argv[1:5]);bl=[]
    for ln in open(sys.argv[5]):
        p=ln.split()
        if p:
            s=frozenset(map(int,p));assert len(p)==k==len(s) and min(s)>=1 and max(s)<=v,ln
            bl.append(s)
    assert len(set(bl))==len(bl),"duplicate"
    P=[0]*(v+1)
    for i,s in enumerate(bl):
        for x in s:P[x]|=1<<i
    n=ok=0
    def rec(start,left,H):
        nonlocal n,ok
        if H[t]: # already hit: all completions fine
            c=comb(v-start+1,left);n+=c;ok+=c;return
        if left==0:n+=1;return
        for x in range(start,v-left+2):
            q=P[x];G=H[:]
            for j in range(t,0,-1):G[j]|=H[j-1]&q
            rec(x+1,left-1,G)
    rec(1,m,[(1<<len(bl))-1]+[0]*t)
    assert n==comb(v,m)
    print("blocks",len(bl),"m-sets",n,"unmet",n-ok,"VALID" if n==ok else "INVALID");return n!=ok
sys.exit(main())
