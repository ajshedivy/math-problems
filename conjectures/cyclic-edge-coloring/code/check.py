# independent check: (a) exhaustive max #colours of cyclic interval colourings of every connected graph n<=6 by plain backtracking,
# (b) build cover strips and test every counting claim of the proof.
import sys,itertools,networkx as nx,random
from networkx.generators.atlas import graph_atlas_g
sys.setrecursionlimit(10000)
def colourings(G,t,limit):
    E=[tuple(e) for e in nx.edge_bfs(G)];V=list(G);d=dict(G.degree());col={};at={v:set() for v in V};out=[]
    if max(d.values())>t:return out
    arcs={v:[frozenset((a+i)%t for i in range(d[v])) for a in range(t if d[v]<t else 1)] for v in V}
    def ok(v): return any(at[v]<=A for A in arcs[v])
    def rec(i):
        if len(out)>=limit:return
        if t-len(set(col.values()))>len(E)-i:return
        if i==len(E):
            out.append(dict(col));return
        u,v=E[i]
        for c in ([0] if i==0 else range(t)):
            if c in at[u] or c in at[v]:continue
            at[u].add(c);at[v].add(c);col[u,v]=c
            if ok(u) and ok(v):rec(i+1)
            at[u].discard(c);at[v].discard(c);del col[u,v]
    rec(0);return out
def strip(G,col,t,N):
    start={}
    for v in G:
        S={c for e,c in col.items() if v in e};D=len(S)
        start[v]=next(a for a in range(t) if {(a+i)%t for i in range(D)}==S)
    H=nx.Graph()
    for (u,v),c in col.items():
        for C in range(1,N*t+1):
            if C%t==c:
                a,b=(u,(C-start[u])//t),(v,(C-start[v])//t)
                assert not H.has_edge(a,b);H.add_edge(a,b,c=C)
    return H
def verify(H,tf):
    for comp in nx.connected_components(H):
        K=H.subgraph(comp);cs=[c for *_,c in K.edges(data='c')];lo,hi=min(cs),max(cs);L=hi-lo+1;assert len(set(cs))==L
        for v in K:
            s=sorted(K[v][w]['c'] for w in K[v]);assert s==list(range(s[0],s[0]+len(s)))
        # layered DP: minimal k then lexicographically least colour sequence, by BFS over sets of (colourseq,path)
        front=[]
        for u,v,c in K.edges(data='c'):
            if c==lo: front+=[((lo,),(u,v)),((lo,),(v,u))]
        best=None
        seen={}
        while best is None:
            fin=[f for f in front if f[0][-1]==hi]
            if fin:best=min(fin);break
            nxt={}
            for s,p in front:
                for w in K[p[-1]]:
                    if w in p:continue
                    q=(s+(K[p[-1]][w]['c'],),p+(w,));key=(p[-1],w)
                    if key in seen: continue
                    if key not in nxt or q<nxt[key]:nxt[key]=q
            for z in nxt:seen[z]=1
            front=list(nxt.values())
        s,p=best;k=len(s);use={}
        for x in range(lo,hi+1):
            if x in s:continue
            i=next(i for i in range(1,k) if s[i-1]<x<s[i])
            w=next(w for w in K[p[i]] if K[p[i]][w]['c']==x);use.setdefault(w,[]).append(i)
        for w,l in use.items():
            if w in p: assert not tf and w==p[0] and l==[2],(w,l,p,s)
            else: assert len(l)<=(1 if tf else 2)
        n=len(K);assert L<=(n-1 if tf else 2*n-k-1)
if __name__=="__main__":
    maxt={};tests=0;res={}
    for G in graph_atlas_g():
        n=len(G)
        if n<2 or n>int(sys.argv[1]) or not nx.is_connected(G):continue
        tf=sum(nx.triangles(G).values())==0;D=max(d for _,d in G.degree());m=G.size();W=0
        for t in range(m,0,-1):   # all colours used => t<=m
            cl=colourings(G,t,3)
            if cl and not W:W=t
            for col in cl:
                verify(strip(G,col,t,6),tf);tests+=1
        if W:
            assert not tf or W<=n,(G.edges(),W); assert D<2 or W*D<=2*n*(D-1),(G.edges(),W); assert W<=2*n-3
            res[n,tf]=max(res.get((n,tf),0),W)
    print("max W_c by (n,trianglefree):",res,"colourings verified",tests)
