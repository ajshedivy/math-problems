import sys,time
from threading import Timer
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
from nearord import build
p=int(sys.argv[1]);Ns=eval(sys.argv[2]);T=float(sys.argv[3])
pw=[(p-1)**i for i in range(10)]
for N in Ns:
    cl,nv,P=build(p,N);t0=time.time()
    with Cadical153(bootstrap_with=cl) as S:
        tm=Timer(T,lambda s:s.interrupt(),[S]);tm.start();r=S.solve_limited(expect_interrupt=True);tm.cancel()
        res=None
        if r:
            m=S.get_model();A=[i for i in range(N) if m[i]>0]
            A=sorted(A,key=lambda a,B=list(A):sum(1 for b in B if b!=a and m[P[b,a]-1]>0))
            res=A
    print(N,r,len(res) if res else '',res,round(time.time()-t0,1),flush=True)
