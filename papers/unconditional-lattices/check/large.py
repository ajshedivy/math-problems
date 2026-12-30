# Sampled upper intervals of the d=4 lattice over F_2, its rank numbers, and the remark on missing sizes. usage: large.py
from lattices import *
import random
random.seed(5)
from math import comb
A={1:{2},2:{3},3:{1},4:{1}};d=4
G=list(it.product((1,-1),repeat=4)); M=buildM(4,A)
# (q,1) in the d=4 lattice, all f, z of size making rank 2 or 3 (one representative of G-type at random), direct construction
def upset(f,z):
    dom={k for k,_ in z}; free=[k for k in range(4) if k not in dom]
    r=rkM(f,A)+len(z); Y=[]
    for g in M:
        if not leM(f,g):continue
        m=4-rkM(g,A)-len(z)
        for c in range(0,m+1):
            for cc in it.combinations(free,c):
                for v in it.product(G,repeat=c):
                    if g!=f or c: Y.append((g,z|frozenset(zip(cc,v))))
    return r,Y
for f in M:
    for n in range(0,5-rkM(f,A)):
        r=rkM(f,A)+n
        if r<2 or r>3: continue
        z=frozenset((k,random.choice(G)) for k in random.sample(range(4),n))
        r,Y=upset(f,z); Y.sort(key=lambda q:rkM(q[0],A)+len(q[1])); ix={q:i for i,q in enumerate(Y)}
        lo=[i for i,q in enumerate(Y) if rkM(q[0],A)+len(q[1])==r+1]
        up=[set() for _ in Y]
        for i in lo:
            for j in range(len(Y)):
                if j not in lo[:0] and i!=j and Y[i][1]<=Y[j][1] and leM(Y[i][0],Y[j][0]): up[i].add(j)
        b=betti(range(len(Y)),up,2)
        assert len(b)==4-r+1 and not any(b[:-1]),(f,z,b)
print('d=4 upper intervals from rank 2 and 3, sampled z: ok')
from collections import Counter
w=Counter(rkM(f,A) for f in M); R=[sum(w[r]*comb(4,k-r)*16**(k-r) for r in range(k+1)) for k in range(5)]+[1]; print(R,sum(R))
# Remark 4.2
for d in range(4,9):
  h=-(-(d-1)//2)
  for t in range(20):
    A={}
    for i in range(1,d+1):
        o=[j for j in range(1,d+1) if j!=i]; random.shuffle(o); A[i]=set(o[:random.choice([h,d-1-h])])
    s=set()
    for i in A:
        for X in(A[i],set(range(1,d+1))-{i}-A[i]):
            for r in range(len(X)+1):
                for c in it.combinations(X,r): s.add(frozenset(c)|{i})
    assert max(map(len,s))==1+h and {len(x) for x in s}==set(range(1,2+h))
print('remark ok')
