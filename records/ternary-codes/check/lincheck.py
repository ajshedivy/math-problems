# Independent exact minimum-distance check of a linear code over GF(p) (p prime) from a generator matrix file (rows of digits).
# Enumerates all p^k messages in chunks with numpy; reports rank, n, k, minimum distance and number of minimum weight codewords.
import sys, numpy as np, itertools
p=int(sys.argv[2])
G=np.array([[int(c) for c in l.strip()] for l in open(sys.argv[1]) if l.strip()],dtype=np.int64)%p
k,n=G.shape
# rank over GF(p)
A=G.copy(); r=0
for c in range(n):
    piv=[i for i in range(r,k) if A[i,c]%p]
    if not piv: continue
    i=piv[0]; A[[r,i]]=A[[i,r]]; inv=pow(int(A[r,c]),p-2,p); A[r]=(A[r]*inv)%p
    for j in range(k):
        if j!=r and A[j,c]: A[j]=(A[j]-A[j,c]*A[r])%p
    r+=1
    if r==k: break
print("n",n,"k",k,"rank",r)
assert r==k
best=n+1; cnt=0
# messages: split into high part (enumerated in python) and low part (numpy block)
lo=min(k,10); hi=k-lo
L=np.array(list(itertools.product(range(p),repeat=lo)),dtype=np.int64)  # p^lo x lo
CL=(L@G[hi:])%p
for h in itertools.product(range(p),repeat=hi):
    base=(np.array(h,dtype=np.int64)@G[:hi])%p if hi else np.zeros(n,dtype=np.int64)
    C=(CL+base)%p
    w=np.count_nonzero(C,axis=1)
    if not any(h): w[0]=n+1   # skip zero codeword
    mn=int(w.min())
    if mn<best: best=mn; cnt=int((w==mn).sum())
    elif mn==best: cnt+=int((w==mn).sum())
print("min distance",best,"codewords of min weight",cnt)
