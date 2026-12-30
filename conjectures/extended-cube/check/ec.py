# Independent sets of EC(n) straight from the published definition. inf coded as 2.
import itertools,sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def run(n,sym):
    V=[v for v in itertools.product((0,1,2),repeat=n) if any(c!=2 for c in v)]
    assert len(V)==3**n-1
    d=lambda u,v:sum(1 for a,b in zip(u,v) if a!=2 and b!=2 and a!=b)
    E=[(i+1,j+1) for i in range(len(V)) for j in range(i) if d(V[i],V[j])==1]
    N=len(V); cl=[[-a,-b] for a,b in E]
    def solver(k):
        c=CardEnc.atleast(lits=list(range(1,N+1)),bound=k,encoding=6); s=Cadical153(bootstrap_with=cl+c.clauses); return s
    s=solver(2**n); r=s.solve(); print(n,"set of size",2**n,"exists:",r,flush=True)
    s=solver(2**n-1); full=[v for v in V if 2 not in v]; tot=0
    dom=lambda u:[i+1 for i,v in enumerate(V) if all(a==2 or a==b for a,b in zip(v,u))]
    for u in full:
        D=dom(u); assert len(D)==2**n-1
        assert all(d(V[i-1],V[j-1])!=1 for i in D for j in D)
        s.add_clause([-x for x in D])   # exclude the 2^n conjectured maximum sets
    print(n,"max sets beyond the 2^n dominated ones:",s.solve(),flush=True)
run(int(sys.argv[1]),0)
