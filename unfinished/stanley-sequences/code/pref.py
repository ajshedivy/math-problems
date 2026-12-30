import sys
from cyc import order_for
from chk import S0, nearmod
p=int(sys.argv[1]);k=int(sys.argv[2]);nlo,nhi=int(sys.argv[3]),int(sys.argv[4])
S=sorted(S0(p,k))
for n in range(nlo,nhi+1):
    if any(n==(p-1)**i for i in range(12)): continue
    A=S[:n]
    for N in range(max(A)//2+1, 3*max(A)+2):
        R=[a%N for a in A]
        if len(set(R))<n: continue
        res=order_for(p,R,N)
        if not isinstance(res,str): print('FOUND n',n,'N',N,res,nearmod(p,res,N),flush=True)
    print('done',n,flush=True)
