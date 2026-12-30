import sys,itertools,networkx as nx,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def even_paths(G,E):
    idx={frozenset(e):i for i,e in enumerate(E)};out=set()
    def dfs(p,es):
        if es and len(es)%2==0: out.add(frozenset(es))
        for w in G[p[-1]]:
            if w not in p: dfs(p+[w],es+[idx[frozenset((p[-1],w))]])
    for v in G: dfs([v],[])
    return out
def pm(adj,S):  # find perfect matching in sharing graph on S
    if not S: return []
    a=S[0]
    for b in S[1:]:
        if adj[a][b]:
            r=pm(adj,[x for x in S if x!=a and x!=b])
            if r is not None: return [(a,b)]+r
    return None
def solve(G,r,k,tl=60):
    E=list(G.edges());m=len(E)
    if m*r==0: return True
    P=[sorted(s) for s in even_paths(G,E)];P.sort(key=len)
    c=itertools.count(1);x=[[next(c) for _ in range(k)] for _ in E]
    y={}
    for a,b in itertools.combinations(range(m),2): y[a,b]=next(c)
    s=Cadical153();top=next(c)-1
    for e in range(m):
        cn=CardEnc.atleast(x[e],r,top_id=top);top=max(top,cn.nv)
        for cl in cn.clauses:s.add_clause(cl)
    for (a,b),v in y.items():
        for i in range(k): s.add_clause([-x[a][i],-x[b][i],v])
    for p in P:
        if len(p)==2:s.add_clause([-y[p[0],p[1]]])
    # symmetry: star at max degree vertex
    v=max(G,key=G.degree);j=0
    for w in G[v]:
        e=next(i for i,q in enumerate(E) if set(q)=={v,w})
        for t in range(r):
            if j>=k: return False
            s.add_clause([x[e][j]]);j+=1
    t0=time.time()
    while True:
        if time.time()-t0>tl: return None
        if not s.solve(): return False
        M=s.get_model();adj=[[False]*m for _ in range(m)]
        for (a,b),v in y.items():
            if any(M[x[a][i]-1]>0 and M[x[b][i]-1]>0 for i in range(k)): adj[a][b]=adj[b][a]=True
        bad=0
        for p in P:
            q=pm(adj,p)
            if q is not None:
                s.add_clause([-y[z] for z in q]);bad+=1
                if bad>200:break
        if not bad:return [[i for i in range(k) if M[x[e][i]-1]>0] for e in range(m)]
def p(G):
    k=max(d for _,d in G.degree())
    while True:
        a=solve(G,1,k)
        if a is None:return None
        if a:return k
        k+=1
if __name__=="__main__":
    from networkx.generators.atlas import graph_atlas_g
    maxn=int(sys.argv[1]);cnt=0;T=time.time()
    for G in graph_atlas_g():
        if G.number_of_nodes()<3 or G.number_of_nodes()>maxn or not nx.is_connected(G):continue
        k=p(G)
        if k is None:print("p timeout",G.edges());continue
        a=solve(G,2,2*k-1,30);cnt+=1
        if a is None:print("p2 timeout",k,G.number_of_nodes(),G.size(),flush=True)
        elif a:print("GAP p=",k,"p2<=",2*k-1,list(G.edges()),a,flush=True)
    print("done",cnt,time.time()-T)
