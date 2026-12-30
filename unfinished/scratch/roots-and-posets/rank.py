import sys,cmath;sys.path.insert(0,'.')
from cact import *
from itertools import combinations_with_replacement as cw
import numpy as np
seen={}
for n in (2,3,4,5):
    P=list(combinations(range(n),2))
    for m in range(n,11 if n<5 else 11):
        for E in cw(P,m):
            deg=[0]*n
            for a,b in E:deg[a]+=1;deg[b]+=1
            if deg!=sorted(deg,reverse=True) or min(deg)<2: continue
            if n==5 and m<10 and len(set(E))<m-1: continue
            if n==5 and m==10 and len(set(E))<10: continue
            h=hvec(n,E)
            if forests(n,E)[-1]==0 or h[-1]==0 or (n,m,tuple(h)) in seen: continue
            b=max((1/(-cmath.log(x))).real for x in np.roots(h[::-1]))
            seen[n,m,tuple(h)]=(m/b if b>1e-9 else 1e9,E)
L=sorted((v[0],k,v[1]) for k,v in seen.items())
print(len(L))
from scan2 import H
best=100
for v,(n,m,h),E in L[:60]:
    res=None
    for k in range(2,20):
        D=n+m*(2*k-1)-2
        if D<50: continue
        if D>=best: break
        if right_roots(shifted(H(list(h),m-n+1,k),D,D-1)): res=(k,D);best=D;print('NEW',v,n,m,h,E,res,flush=True);break
print(L[:5],best)
