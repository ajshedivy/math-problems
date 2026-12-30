# networkx verification: definition-level test (no square-graph shortcut)
import networkx as nx, sys
def build(nu):
    G=nx.Graph(); col={}
    hub=[('u',i) for i in range(6)]
    # blocks 0..5: block j joins hub j and hub j+1. even j: hub edge + nu-1 mids ; odd j: nu+1 mids
    blk=[[c for c in range((j%3)*(nu+1),(j%3+1)*(nu+1))] for j in range(6)]
    for j in range(6):
        a,b=hub[j],hub[(j+1)%6]; cs=blk[j][:]
        if j%2==0:
            G.add_edge(a,b); col[a]=cs.pop(0); col[b]=cs.pop(0)
        for c in cs:
            m=('m',j,c); G.add_edge(a,m); G.add_edge(m,b); col[m]=c
    return G,col
def ok(G,col,r):
    return all(col[a]!=col[b] for a,b in G.edges) and all(len({col[w] for w in G[v]})>=min(G.degree(v),r) for v in G)
def sp(G):
    G=nx.Graph(G)   # K4-minor-free iff reducible by deleting deg<=1 / suppressing deg 2
    while len(G):
        v=min(G,key=G.degree)
        if G.degree(v)>2: return False
        N=list(G[v]); G.remove_node(v)
        if len(N)==2: G.add_edge(*N)
    return True
for nu in range(2,16):
    r=2*nu+1;k=3*r//2+2; G,col=build(nu)
    assert k==3*nu+3 and sp(G) and nx.is_connected(G) and ok(G,col,r) and set(col.values())==set(range(k))
    moves=0
    for v in G:
        o=col[v]
        for c in range(k):
            if c!=o:
                col[v]=c; moves+=ok(G,col,r); col[v]=o
    print(r,k,len(G),G.size(),max(dict(G.degree).values()),"legal moves",moves)
    assert moves==0
