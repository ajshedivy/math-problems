# For every exceptional prime Q: exact minimum over reals of  sum_v (r-m_v(s))  s.t. m_v(s)<=r, r>=4, s_u>=1 (u not in a triangle), s_t=1 (t in a triangle)
# compare with demand D. Exact rational arithmetic: enumerate via LP dual found by scipy-free simplex (sympy lpmin).
import re,ast
from sympy import symbols,Rational
from sympy.solvers.simplex import lpmin
for line in open('primes.out'):
    if 'adj' not in line: n=line.split()[0]; continue
    D,T,m,adj=[ast.literal_eval(x) for x in re.match(r"\s*D (\d+) T (.*) m (.*) adj (.*)",line).groups()]
    N=len(adj); U=[v for v in range(N) if v not in T]
    if any(m[v]==1 and all(w in T for w in adj[v]) for v in U): print(N,"D",D,"skip: vertex with m=1 in every blow-up"); continue
    r=symbols('r'); s={v:(symbols('s%d'%v) if v in U else 1) for v in range(N)}
    M=[]
    for v in range(N):
        tri=[w for w in adj[v] if any(x in adj[w] for x in adj[v])]
        comps=set(frozenset([w]+[x for x in tri if x in adj[w]]) for w in tri)
        M.append(len(comps)+sum(s[w] for w in adj[v] if w not in tri))
    for v in range(N):
        val=M[v] if isinstance(M[v],int) else M[v].subs({s[u]:1 for u in U}); assert val==m[v],(v,val,m)
    cons=[r>=4]+[s[u]>=1 for u in U]+[M[v]<=r for v in range(N)]
    val,_=lpmin(sum(r-M[v] for v in range(N)),cons)
    print(N,"D",D,"min supply",val,"OK strict" if val>D else "PROBLEM",_)
