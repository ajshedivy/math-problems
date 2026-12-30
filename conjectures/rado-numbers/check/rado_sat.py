# Rado numbers by SAT solver, for papers/rado-numbers, Section 3 (needs python-sat; run without arguments).
# Prints R(x+qy=q^2 z) for q <= 7, and all pairs (a,b) with a <= 13, a >= 2b-1 and R(x+ay=abz) != a^2.
# Expected: only (13,6) with 182, besides the degenerate pair (1,1) with 5.
import sys
from pysat.solvers import Cadical153
def sols(p,r,s,N):
    for x in range(1,N+1):
        for y in range(1,N+1):
            t=p*x+r*y
            if t>s*N: break
            if t%s==0: yield x,y,t//s
def col(p,r,s,N):
    S=Cadical153()
    for t in sols(p,r,s,N):
        c=sorted(set(t)); S.add_clause(c); S.add_clause([-v for v in c])
    return S.solve()
def R(p,r,s,start=1):
    N=start
    while col(p,r,s,N): N+=1
    return N
if __name__=="__main__":
    print("q:R",[(q,R(1,q,q*q)) for q in range(1,8)])
    bad=[]
    for a in range(1,14):
        for b in range(1,(a+1)//2+1):
            assert a>=2*b-1
            r=R(1,a,a*b,max(1,a*a-1) if a>1 else 1)
            # colourability is monotone in N
            if r!=a*a: bad.append((a,b,r))
            if r==a*a-1: print("LOW",a,b)
    print("a<=13, exceptions:",bad)
