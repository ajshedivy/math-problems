# exact W_c by SAT, from the definition. usage: wc_sat.py full|above  < graph6 lines ; prints n m Delta trianglefree Wc g6
import sys
from pysat.solvers import Cadical153
def g6(s):
    n=ord(s[0])-63; bits=[(ord(c)-63)>>i&1 for c in s[1:] for i in range(5,-1,-1)]
    k=0;E=[]
    for j in range(1,n):
        for i in range(j):
            if bits[k]:E.append((i,j))
            k+=1
    return n,E
def color(n,E,t):
    m=len(E)
    if t>m: return None
    inc=[[] for _ in range(n)]
    for i,(u,v) in enumerate(E): inc[u].append(i);inc[v].append(i)
    if max(map(len,inc))>t: return None
    x=lambda e,c:1+e*t+c
    s=lambda v,c:1+m*t+v*t+c
    with Cadical153() as S:
        S.add_clause([x(0,0)])            # rotation symmetry
        for e in range(m):
            S.add_clause([x(e,c) for c in range(t)])
            for a in range(t):
                for b in range(a): S.add_clause([-x(e,a),-x(e,b)])
        for v in range(n):
            d=len(inc[v])
            for i in inc[v]:
                for j in inc[v]:
                    if i<j:
                        for c in range(t): S.add_clause([-x(i,c),-x(j,c)])
            S.add_clause([s(v,c) for c in range(t)])
            for c in range(t):            # start c => all edges in window c..c+d-1
                w={(c+k)%t for k in range(d)}
                for e in inc[v]:
                    for q in range(t):
                        if q not in w: S.add_clause([-s(v,c),-x(e,q)])
        for c in range(t): S.add_clause([x(e,c) for e in range(m)])
        if not S.solve(): return None
        M=set(l for l in S.get_model() if l>0)
        col=[next(c for c in range(t) if x(e,c) in M) for e in range(m)]
    # recheck
    assert set(col)==set(range(t))
    for v in range(n):
        cs={col[e] for e in inc[v]}; assert len(cs)==len(inc[v])
        assert not cs or any(cs=={(a+k)%t for k in range(len(cs))} for a in range(t))
    return col
def tf(n,E):
    A=[set() for _ in range(n)]
    for u,v in E:A[u].add(v);A[v].add(u)
    return all(not(A[u]&A[v]) for u,v in E)
if __name__=="__main__":
  for l in sys.stdin:
    l=l.strip(); n,E=g6(l); f=tf(n,E); m=len(E)
    dg=[sum(v in e for e in E) for v in range(n)]; D=max(dg)
    lo = 1 if sys.argv[1]=="full" else ((n if f else 2*n-3)+1)
    W=0
    cap=(n+D-2 if f else 2*n+D-4) if n>2 else m
    for t in range(min(m,cap),lo-1,-1):
        if color(n,E,t): W=t;break
    print(n,m,D,int(f),W,l,flush=True)
