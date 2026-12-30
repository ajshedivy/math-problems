import sys,numpy as np
from math import comb
f,v=sys.argv[1],int(sys.argv[2]); B=np.sort(np.loadtxt(f,dtype=np.int64),axis=1)-1
assert B.min()>=0 and B.max()<v and (np.diff(B,axis=1)>0).all() and len(np.unique(B,axis=0))==len(B)
C=np.array([[comb(n,r) for r in range(7)] for n in range(v+1)],dtype=np.int64)
hit=np.zeros(comb(v,6),bool); r=lambda S:sum(C[S[:,i],i+1] for i in range(6))
hit[r(B)]=True
for drop in range(6):
    R=np.delete(B,drop,1)
    for x in range(v):
        ok=~(R==x).any(1); hit[r(np.sort(np.c_[R[ok],np.full(ok.sum(),x)],axis=1))]=True
print(f'v={v} tickets={len(B)} draws={len(hit)} missed={int((~hit).sum())}')
