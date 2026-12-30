import sys
from pysat.solvers import Cadical153
def clauses(a,N,kind):
    S=set()
    for x in range(1,N+1):
        for y in range(1,N+1):
            if kind=='lit':
                t=x+a*(x+y)
                if t%(2*a)==0 and t//(2*a)<=N: S.add(frozenset((x,y,t//(2*a))))
            else:
                if x%a: break
                for z in range(y,N+1):
                    t=x+a*(y+z)
                    if t%(2*a)==0 and t//(2*a)<=N: S.add(frozenset((x,y,z,t//(2*a))))
    return S
def ok(a,N,k):
    s=Cadical153()
    for f in clauses(a,N,k):
        s.add_clause(list(f)); s.add_clause([-v for v in f])
    return s.solve()
for a in range(1,int(sys.argv[2])+1):
    N=1; 
    # colourability is monotone in N, so find first uncolourable; scan small, test a^2-1,a^2 for larger
    if a<=4:
        while ok(a,N,sys.argv[1]) and N<400: N+=1
        print(sys.argv[1],a,"R =",N if N<400 else ">=400","a^2 =",a*a,flush=True)
    else: print(sys.argv[1],a,"colourable a^2-1:",ok(a,a*a-1,sys.argv[1]),"a^2:",ok(a,a*a,sys.argv[1]),flush=True)
