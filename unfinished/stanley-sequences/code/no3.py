import sys,time
from pysat.solvers import Cadical153
from nearord import build
p=int(sys.argv[1])
for N in eval(sys.argv[2]):
    t0=time.time();cl,nv,P=build(p,N)
    with Cadical153(bootstrap_with=cl) as S: r=S.solve()
    print(N,r,round(time.time()-t0,1),flush=True)
