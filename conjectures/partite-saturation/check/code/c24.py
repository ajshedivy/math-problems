"""Conjecture 24: build saturated graph from own (7,5,10) graph; check definition of alpha; then direct sat(n,7,6) check on blow-ups."""
from ind import *
def omega(g): return max((len(c) for c in nx.find_cliques(g)),default=0) if len(g) else 0
def saturated(g,part,r):
    if omega(g)>=r: return False
    return all(omega(g.subgraph(set(g[a])&set(g[b])))>=r-2 for a,b in I.combinations(g,2) if part[a]!=part[b] and not g.has_edge(a,b))
def build(part,E,k,r):
    n=len(part);part=part+list(range(k));g=nx.Graph();g.add_nodes_from(range(n+k));g.add_edges_from(E);X=range(n,n+k)
    for v in range(n):
        for x in X:
            if part[x]!=part[v]: g.add_edge(v,x)
    for a,b in I.combinations(range(n),2):
        if part[a]!=part[b] and not g.has_edge(a,b) and omega(g.subgraph(set(g[a])&set(g[b])))<r-2: g.add_edge(a,b)
    return g,part,X
def run(k,r,sizes,blow=()):
    part,E=find(k,r-1,sizes);assert is_good(part,E,k,r-1)[0]
    g,part,X=build(part,E,k,r);assert saturated(g,part,r)
    assert not any(g.has_edge(a,b) for a,b in I.combinations(X,2)) and sorted(part[x] for x in X)==list(range(k))
    e=sum(1 for a,b in g.edges if (a in X)!=(b in X));print((k,r),'alpha <=',e,'conjectured',(k-1)*(4*r-k-6),flush=True)
    for n in blow:   # n vertices in every part: replace x_i by copies
        h=g.copy();p=list(part)
        for x in X:
            for _ in range(n-part.count(part[x])):
                v=len(p);p.append(part[x]);h.add_node(v);h.add_edges_from((v,w) for w in g[x])
        assert all(p.count(i)==n for i in range(k)) and saturated(h,p,r)
        print('  n =',n,'edges',h.number_of_edges(),'=',e,'n +',h.number_of_edges()-e*n)
run(7,6,(2,2,2,1,1,1,1),(4,8,12))
run(8,7,(3,3,2,1,1,1,1,1)) if 0 else None
run(8,7,(2,)*5+(1,)*3) if 0 else None
