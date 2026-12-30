# separate exact check: alpha(EC(n)) and all maximum independent sets, by SAT
import itertools,sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc
for n in range(1,5):
    V=[v for v in itertools.product((0,1,2),repeat=n) if any(x!=2 for x in v)]
    adj=lambda x,y: sum(1 for a,b in zip(x,y) if a!=2 and b!=2 and a!=b)==1
    cl=[[-i-1,-j-1] for i in range(len(V)) for j in range(i) if adj(V[i],V[j])]
    def solver(k):
        c=CardEnc.atleast(list(range(1,len(V)+1)),k,encoding=1); s=Cadical153(bootstrap_with=cl+c.clauses); return s
    assert not solver(2**n).solve()
    s=solver(2**n-1); found=set()
    while s.solve():
        m=[i for i in s.get_model() if 0<i<=len(V)]
        found.add(frozenset(V[i-1] for i in m)); s.add_clause([-i for i in m])
    exp={frozenset(v for v in V if all(a==2 or a==b for a,b in zip(v,y))) for y in itertools.product((0,1),repeat=n)}
    print(n,len(V),"alpha",2**n-1,"max sets",len(found),"all dominated:",found==exp,flush=True)
