# Written from the definition only: proper colouring, |c(N(v))| >= min(d(v),r); moves change one vertex.
# usage: hued_check.py ; builds the claimed graph for r=2n+1, tests every claim directly.
import itertools
def build(n):
    adj={}; col={}
    def e(a,b): adj.setdefault(a,set()).add(b); adj.setdefault(b,set()).add(a)
    for j in range(6):
        C=[(j%3)*(n+1)+i for i in range(n+1)]
        a,b=('u',j),('u',(j+1)%6)
        if j%2==0: e(a,b); col[a]=C.pop(); col[b]=C.pop()
        for i,c in enumerate(C): m=(j,i); e(a,m); e(m,b); col[m]=c
    return adj,col
def okat(adj,col,r,v): 
    s={col[w] for w in adj[v]}
    return col[v] not in s and len(s)>=min(len(adj[v]),r)
def k4free(adj):
    A={v:set(s) for v,s in adj.items()}
    while A:
        v=next((v for v in A if len(A[v])<=2),None)
        if v is None: return False
        N=list(A.pop(v))
        for w in N: A[w].discard(v)
        if len(N)==2: A[N[0]].add(N[1]); A[N[1]].add(N[0])
    return True
for n in range(1,26):
    r=2*n+1; k=3*r//2+2; adj,col=build(n)
    assert len(adj)==6*n+6 and max(map(len,adj.values()))==r and k4free(adj)
    assert all(okat(adj,col,r,v) for v in adj) and set(col.values())==set(range(k))
    legal=0
    for v in adj:
        o=col[v]
        for c in range(k):
            if c!=o:
                col[v]=c; legal+=all(okat(adj,col,r,w) for w in adj); col[v]=o
    # with k+1 colours the colouring must not be isolated
    free=0
    for v in adj:
        o=col[v]; col[v]=k; free+=all(okat(adj,col,r,w) for w in adj); col[v]=o
    print(f"r={r} k={k} |V|={len(adj)} K4-minor-free valid; legal single moves with k colours: {legal}; with one extra colour: {free}")
    assert legal==0 and free>0
