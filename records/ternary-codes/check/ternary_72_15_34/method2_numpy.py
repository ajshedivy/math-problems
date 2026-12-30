"""Second, independent method: numpy matrix products over all coefficient vectors.
Rank is checked by counting distinct codewords (must be 3^k), not by elimination.
Also applies the MacWilliams transform: the dual's weight distribution must be
non-negative integers, which catches most counting errors."""
import sys, numpy as np
from fractions import Fraction
from math import comb
rows=[l.strip() for l in open(sys.argv[1]) if l.strip()]
G=np.array([[int(c) for c in r] for r in rows],dtype=np.int64)
k,n=G.shape
# all coefficient vectors, base-3 digits of 0..3^k-1
N=3**k
W=np.zeros(n+1,dtype=np.int64)
hashes=[]
pw=np.array([pow(3,j,(1<<61)-1) for j in range(n)],dtype=object)
rng=np.random.default_rng(1); R=rng.integers(1,2**62,size=n,dtype=np.int64)  # random linear hash
CH=1<<18
for start in range(0,N,CH):
    idx=np.arange(start,min(N,start+CH),dtype=np.int64)
    U=np.empty((len(idx),k),dtype=np.int64); t=idx.copy()
    for i in range(k): U[:,i]=t%3; t//=3
    C=(U@G)%3
    W+=np.bincount((C!=0).sum(1),minlength=n+1)
    hashes.append((C*R).sum(1))   # wraps mod 2^64; fine as a hash
h=np.concatenate(hashes)
distinct=len(np.unique(h))
print(f"n={n} k={k} codewords enumerated={W.sum()} distinct(hash)={distinct} (3^k={N})")
d=next(w for w in range(1,n+1) if W[w])
print("min distance =",d,"A_d =",W[d])
print("weight distribution:"," ".join(f"{w}:{W[w]}" for w in range(n+1) if W[w]))
# MacWilliams: B_j = 1/|C| sum_i A_i K_j(i), K_j(i)=sum_s (-1)^s (q-1)^{j-s} C(i,s) C(n-i,j-s)
q=3
B=[]
for j in range(n+1):
    s_=sum(int(W[i])*sum((-1)**s*(q-1)**(j-s)*comb(i,s)*comb(n-i,j-s) for s in range(j+1)) for i in range(n+1))
    B.append(Fraction(s_,N))
ok=all(b.denominator==1 and b>=0 for b in B)
print("MacWilliams dual distribution integral & non-negative:",ok, " dual size check:",sum(B)==3**(n-k))
dd=next(j for j in range(1,n+1) if B[j]); print("dual minimum distance =",dd,"B =",B[dd])
