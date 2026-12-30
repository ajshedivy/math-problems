import sys,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
from sat1 import build
from threading import Timer
p=int(sys.argv[1]);Ns=eval(sys.argv[2]);T=float(sys.argv[3])
import signal
class TO(Exception):pass
def h(*a): raise TO()
from pysat.solvers import Glucose4
pw=[(p-1)**i for i in range(9)]
for N in Ns:
    cl,nv=build(p,N); res=[];t0=time.time()
    hi=max(w for w in pw if w<=N); 
    # sizes in between powers
    for w in pw:
        if w>=N or w<(p-1): continue
        up=w*(p-1)-1; lo=w+1
        if up<int(N**0.55): continue
        c1=CardEnc.atleast(lits=list(range(1,N+1)),bound=lo,top_id=nv,encoding=EncType.totalizer)
        c2=CardEnc.atmost(lits=list(range(1,N+1)),bound=min(up,N-1),top_id=max(nv,c1.nv),encoding=EncType.totalizer)
        with Glucose4(bootstrap_with=cl+c1.clauses+c2.clauses) as S:
            tm=Timer(T,lambda s:s.interrupt(),[S]);tm.start()
            r=S.solve_limited(expect_interrupt=True);tm.cancel()
            m=[i for i in range(N) if S.get_model()[i]>0] if r else None
        res.append((lo,up,r,len(m) if m else None,m))
    print(N,[(a,b,c,d) for a,b,c,d,e in res if c is not False],[e for *_,e in res if e],round(time.time()-t0,1),flush=True)
