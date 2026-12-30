import sys,time,math
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
def build(n,K=None):
    # vars 1..n membership; S 3AP-free; maximal: for each x not in S exists a,b in S with {a,b,x} 3AP
    pool=IDPool(start_from=n+1); cl=[]
    aps=[(a,a+d,a+2*d) for d in range(1,n) for a in range(1,n-2*d+1)]
    for t in aps: cl.append([-t[0],-t[1],-t[2]])
    for x in range(1,n+1):
        ors=[x]
        for t in aps:
            if x in t:
                o=[y for y in t if y!=x]
                p=pool.id(('p',x,o[0],o[1])); cl.append([-p,o[0]]); cl.append([-p,o[1]]); ors.append(p)
        cl.append(ors)
    return cl,pool
def mu(n):
    cl,pool=build(n)
    lo=1
    for K in range(1,n+1):
        e=CardEnc.atmost(list(range(1,n+1)),bound=K,vpool=pool,encoding=EncType.seqcounter)
        s=Cadical153(bootstrap_with=cl+e.clauses)
        if s.solve():
            m=s.get_model(); return K,[v for v in range(1,n+1) if m[v-1]>0]
if __name__=="__main__":
  t0=time.time()
  for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
      k,S=mu(n)
      flag='' if k>=math.sqrt(n) else '  <-- below sqrt(n)'
      print(n,k,S,flag,round(time.time()-t0,1),flush=True)
  