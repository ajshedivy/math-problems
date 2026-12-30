import sys,time
from mu import build
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
for n in map(int,sys.argv[2:]):
    K=int(sys.argv[1]); t=time.time()
    cl,pool=build(n)
    e=CardEnc.atmost(list(range(1,n+1)),bound=K,vpool=pool,encoding=EncType.seqcounter)
    s=Cadical153(bootstrap_with=cl+e.clauses); r=s.solve()
    print(n,'K',K,'SAT' if r else 'UNSAT', [v for v in range(1,n+1) if r and s.get_model()[v-1]>0], round(time.time()-t,1),flush=True)
