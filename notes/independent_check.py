# independent checker: hued colouring example, grids, GQ(2,2)
from itertools import combinations, permutations
def hued(r):
    n=(r-1)//2; k=3*(r//2)+0; k=(3*r)//2+2
    adj={}; col={}
    def e(a,b): adj.setdefault(a,set()).add(b); adj.setdefault(b,set()).add(a)
    for j in range(6):
        base=(j%3)*(n+1); a,b=('u',j),('u',(j+1)%6)
        if j%2==0:
            e(a,b); X=[a,b]+[('w',j,i) for i in range(n-1)]
        else: X=[('w',j,i) for i in range(n+1)]
        for v in X:
            if v[0]=='w': e(v,a); e(v,b)
        for i,v in enumerate(X): assert v not in col; col[v]=base+i
    def ok(c): return all(c[v]!=c[w] for v in adj for w in adj[v]) and all(len({c[w] for w in adj[v]})>=min(r,len(adj[v])) for v in adj)
    assert k==3*n+3 and set(col.values())==set(range(k)) and ok(col)
    moves=sum(ok({**col,v:c}) for v in adj for c in range(k) if c!=col[v])
    # series-parallel reduction => K4-minor-free
    g={v:set(s) for v,s in adj.items()}
    while True:
        v=next((v for v in g if len(g[v])<=2),None)
        if v is None: break
        N=g.pop(v)
        for w in N: g[w].discard(v)
        if len(N)==2: a,b=N; g[a].add(b); g[b].add(a)
    return len(adj),k,moves,not g
for r in (5,7,9,11): print('hued r',r,hued(r))
def find(E,pattern):
    # pattern: set of index pairs that meet; others must be disjoint; meeting points of required distinctness follow from linearity
    m=max(max(p) for p in pattern)+1
    def rec(ch):
        i=len(ch)
        if i==m: return ch
        for x in E:
            if x in ch: continue
            if all((len(x&ch[j])==1)==((j,i) in pattern) for j in range(i)):
                if (r:=rec(ch+[x])): return r
        return None
    return rec([])
P5={(0,1),(1,2),(2,3),(3,4)}
def common(E):  # C3 and P4'' handled directly
    tri=any(a&b and b&c and a&c and not a&b&c for a,b,c in combinations(E,3))
    p4pp=False
    for a,b,c,d in permutations(E,4):
        if len(a&b)==1 and len(b&c)==1 and len(c&d)==1 and not a&c and not a&d and not b&d:
            x=a&b
            for f in E:
                if f not in (a,b,c,d) and x<=f and not (f-x)&(a|b|c|d): p4pp=True
    return tri,p4pp
for r in (4,5,6):
    E=[frozenset((i,j) for j in range(r)) for i in range(r)]+[frozenset((i,j) for i in range(r)) for j in range(r)]
    lin=all(len(a&b)<=1 for a,b in combinations(E,2))
    print('grid',r,'linear',lin,'C3',common(E)[0],'P5',find(E,P5),'edges',len(E),'bound',3*r*r/(3*r-5),'n>=5r-4',r*r>=5*r-4)
pts=[frozenset(p) for p in combinations(range(6),2)]
E=[frozenset(t) for t in combinations(pts,3) if len(frozenset().union(*t))==6]
print('GQ',len(pts),len(E),'linear',all(len(a&b)<=1 for a,b in combinations(E,2)),'C3,P4pp',common(E),'bound',45/4)
