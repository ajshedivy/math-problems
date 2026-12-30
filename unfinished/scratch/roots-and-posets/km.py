# h*-vectors of symmetric edge polytopes of complete multipartite graphs
import sys
from math import comb
from functools import lru_cache
@lru_cache(None)
def w1(a,p,n): # vectors in Z^a with positive part sum p, negative part sum n
    s=0
    for j in range(0,a+1):
        P=1 if (p==0 and j==0) else (comb(p-1,j-1) if j>=1 and p>=1 else 0)
        if not P: continue
        r=a-j
        for k in range(0,r+1):
            Q=1 if (n==0 and k==0) else (comb(n-1,k-1) if k>=1 and n>=1 else 0)
            if Q: s+=comb(a,j)*comb(r,k)*P*Q
    return s
@lru_cache(None)
def C(a,N,t): # points with p+n>t in one part of size a, m<=t
    s=0
    for m in range(t+1):
        for p in range(m+1):
            for n in range(max(0,t+1-p),m+1): s+=w1(a,p,n)*w1(N-a,m-p,m-n)
    return s
@lru_cache(None)
def tot(N,t): return sum(w1(N,m,m) for m in range(t+1))
def hstar(parts):
    N=sum(parts);d=N-1;H=d//2
    E=[tot(N,t)-sum(C(a,N,t) for a in parts) for t in range(H+1)]
    h=[sum((-1)**i*comb(d+1,i)*E[j-i] for i in range(j+1)) for j in range(H+1)]
    return h+h[:d-H][::-1]
def parts(n,mx=None):
    mx=mx or n
    if n==0: yield ();return
    for a in range(min(n,mx),0,-1):
        for r in parts(n-a,a): yield (a,)+r
if __name__=='__main__':
    lo,hi=int(sys.argv[1]),int(sys.argv[2])
    for N in range(lo,hi+1):
        for p in parts(N):
            if len(p)>=2: print("{t1(%s,%s)};"%(list(p),hstar(p)))
