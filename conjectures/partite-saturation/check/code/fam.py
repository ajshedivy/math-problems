"""Own implementation of Lemma A and Lemma B from the prose; every pair r<=9 in the failing range: good graph of size <= 4r-k-3; and Theorem 2 for k<2r-4, r<=9."""
from ind import *
from c24lib import build,saturated,omega
def lemA(a,b):
    (P,E,k,r),(Q,F,l,s)=a,b;n,m=len(P),len(Q);R=list(P)+[q+k for q in Q]
    g=nx.Graph();g.add_nodes_from(range(n+m+6));g.add_edges_from(E);g.add_edges_from((u+n,v+n) for u,v in F)
    g.add_edges_from((u,n+v) for u in range(n) for v in range(m))
    x1,y1,z1,x2,y2,z2=N=range(n+m,n+m+6);R+=[0,0,1,k,k,k+1]
    g.add_edges_from((u,v) for u in N for v in range(n+m) if R[u]!=R[v])
    g.add_edges_from([(x1,z1),(x2,z2),(y1,y2),(y1,z2),(z1,y2),(z1,z2)]);return R,list(g.edges),k+l,r+s+1
def lemB(G):
    P,E,k,r=G;n=len(P);g=nx.Graph();g.add_nodes_from(range(n));g.add_edges_from(E);pick=None
    for a,b in I.combinations(range(n),2):
        if P[a]!=P[b] and not g.has_edge(a,b):
            if omega(g.subgraph(set(g[a])&set(g[b])))>=r-2: pick=(a,b)
            else: g.add_edge(a,b)
    a,b=pick;x,y=n,n+1;g.add_edge(a,b)
    g.add_edges_from((x,v) for v in range(n) if v!=a);g.add_edges_from((y,v) for v in range(n) if v!=b)
    return list(P)+[k,k+1],list(g.edges),k+2,r+1
def base(k,r,sz): p,e=find(k,r,sz);return p,e,k,r
R=9
D={(7,5):base(7,5,(2,2,2,1,1,1,1)),(8,6):base(8,6,(3,3,2,1,1,1,1,1)),(7,6):base(7,6,(2,)*7),(8,7):base(8,7,(3,)+(2,)*7)}
e21=([],[],2,1)
for c in range(5,R): D[c+4,c+3]=lemA(e21,D[c+2,c+1])
for r in range(6,R+1):
    for k in range(r+1,2*r-2):
        if (k,r) not in D: D[k,r]=lemB(D[k-2,r-1])
n=0
for r in range(4,R+1):
    for k in range(r+1,2*r-2):
        if (k,r) in((5,4),(6,5)): continue
        P,E,_,_=D[k,r];assert is_good(P,E,k,r)==(True,'good') and len(P)==4*r-k-3,(k,r);n+=1
print(n,'pairs of Conjecture 13 fail, r <=',R,flush=True);m=0
for r in range(6,R+1):
    for k in range(r+1,2*r-4):
        P,E,_,_=D[k,r-1];g,part,X=build(list(P),E,k,r);assert saturated(g,part,r)
        e=sum(1 for a,b in g.edges if (a in X)!=(b in X));assert e==(k-1)*(4*r-k-7)<(k-1)*(4*r-k-6);m+=1
print(m,'pairs of Conjecture 24 fail, r <=',R)
