import sys, numpy as np
bad=0; cnt=0; mx=0
for line in open(sys.argv[1]):
    a=list(map(int,line.split())); n=a[0]; L=np.array(a[1:],dtype=np.int64)
    assert len(L)==n
    assert sorted(L.tolist())==list(range(1,2*n,2)), n
    I=np.arange(1,n+1,dtype=np.int64)
    G=np.gcd.outer(I,I)==1
    H=np.gcd.outer(L,L)==1
    if np.any(G & ~H): bad+=1; print("BAD",n)
    cnt+=1; mx=max(mx,n)
print("checked",cnt,"orders up to",mx,"bad",bad)
