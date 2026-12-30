# Checks on the general construction: supports of M for all choices of A_i when d=4; size and rank numbers of L for d=4;
# full test data for L with d=3 written for refcheck.cpp.  usage: generalcheck.py OUTFILE
import sys, itertools as it
from math import comb
def C(S):
    S=sorted(S); return [frozenset((c,e) for c,e in zip(S,v) if e) for v in it.product((0,1,-1),repeat=len(S)) if any(v)]
def Mels(d,A):
    out=[None]
    for i in range(1,d+1):
        B=set(range(1,d+1))-{i}-set(A[i])
        for e in (1,-1): out+=[(i,e,0,a) for a in C(A[i])]+[(i,e,1,frozenset())]+[(i,e,2,b) for b in C(B)]
    return out
def rk(f,A): return 0 if f is None else len(f[3])+(0 if f[2]==0 else len(A[f[0]])+(1 if f[2]==1 else 1))
supp=lambda f: frozenset() if f is None else frozenset({f[0]}|{c for c,_ in f[3]})
def missing(d,A):
    s={supp(f) for f in Mels(d,A)}
    return [I for r in range(1,d) for I in map(frozenset,it.combinations(range(1,d+1),r)) if I not in s]
show=lambda L:[''.join(map(str,sorted(I))) for I in L]
print('ours   ',show(missing(4,{1:{2},2:{3},3:{1},4:{1}})))
print('theirs ',show(missing(4,{1:{2},2:{1},3:{1},4:{1}})))
print('alt    ',show(missing(4,{1:{4},2:{3},3:{2},4:{1}})))
for d in (4,5,6,7,8):   # criterion of the corollary, balanced partitions
    A={i:set([j for j in range(1,d+1) if j!=i][:(d-1)//2]) for i in range(1,d+1)}
    m=set(missing(d,A)); k=1+-(-(d-1)//2)
    assert all(I in m for r in range(k+1,d) for I in map(frozenset,it.combinations(range(1,d+1),r)))
    print('d',d,'missing',len(m),'of',2**d-1,'; smallest missing size',min(map(len,m)) if m else None)
d=4;A={1:{2},2:{3},3:{1},4:{1}}; w=[0]*5
for f in Mels(d,A): w[rk(f,A)]+=1
R=[sum(w[r]*comb(d,k-r)*(2**d)**(k-r) for r in range(k+1)) for k in range(d+1)]+[1]
print('d=4: |M|',sum(w)+1,'rank numbers of L',R,'size',sum(R))
