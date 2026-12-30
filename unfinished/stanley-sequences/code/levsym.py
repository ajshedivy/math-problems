import sys,time
from threading import Timer
from pysat.solvers import Glucose4
from lev import build
from chk import nearmod
from math import gcd
p=int(sys.argv[1]);Ns=eval(sys.argv[2]);K=int(sys.argv[3]);TL=float(sys.argv[4]);ords=eval(sys.argv[5])
for N in Ns:
  for o in ords:
    us=[u for u in range(2,N) if gcd(u,N)==1 and pow(u,o,N)==1 and all(pow(u,j,N)!=1 for j in range(1,o))]
    if not us: continue
    u=us[0]
    t0=time.time();cl,t=build(p,N,K)
    for x in range(N): cl.append([-(x+1),(u*x%N)+1])
    with Glucose4(bootstrap_with=cl) as S:
        tm=Timer(TL,lambda s:s.interrupt(),[S]);tm.start();r=S.solve_limited(expect_interrupt=True);tm.cancel();A=None
        if r:
            m=set(l for l in S.get_model() if l>0)
            lev=lambda i:sum(1 for k in range(1,K) if t[i,k] in m)
            A=sorted([i+N*lev(i) for i in range(N) if (i+1) in m])
    print(N,o,u,r,len(A) if A else '',A, nearmod(p,A,N) if A else '',round(time.time()-t0,1),flush=True)
