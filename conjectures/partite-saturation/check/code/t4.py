"""Theorem 4, own implementation. State = set of (missing old+new parts count-type) handled by direct semantics, no code shared with partite_chain.py.
Profile: T0, family of T(X), family of T(X,Y); traces are frozensets of labels a..e. Also direct SAT-free check of k=17..23 by DP over parts with vertex sets."""
import itertools as I,re,ast
src=open('../../code/partite_chain.py').read()
PARTS=ast.literal_eval(re.search(r'^PARTS = (.*)$',src,re.M).group(1));H0=ast.literal_eval(re.search(r'^H = (\[.*)$',src,re.M).group(1));W0=ast.literal_eval(re.search(r'^W = (.*)$',src,re.M).group(1))
MARK=[('a','b'),('a','c'),('b','c'),('d','e')]
def nbrs(H,n):
    N=[set() for _ in range(n)]
    for u,v in H: N[u].add(v);N[v].add(u)
    return N
def profile(parts,H,W):
    n=sum(map(len,parts));lab=dict(zip(W,'abcde'));rm=[{W['abcde'.index(p)],W['abcde'.index(q)]} for p,q in MARK]
    assert all(any(set(h)==m for h in H) for m in rm);N=nbrs([h for h in H if set(h) not in rm],n)
    pos={v:i for i,p in enumerate(parts) for v in p};assert len(pos)==n and all(pos[u]!=pos[v] for u,v in H)
    st={(frozenset(),frozenset(),frozenset())}
    for i,p in enumerate(parts):
        nx=set()
        for D,F,t in st:
            if len(D)<2: nx.add((D|{i},F,t))
            for v in p:
                if v not in F: nx.add((D,(F|{w for w in N[v] if pos[w]>i})-set(p),t|{lab[v]} if v in lab else t))
        st={(D,F-set(p),t) for D,F,t in nx}
    T={}
    for D,F,t in st: T.setdefault(D,set()).add(t)
    k=len(parts);g=lambda *x:frozenset(T.get(frozenset(x),()))
    return g(),{g(i) for i in range(k)},{g(i,j) for i,j in I.combinations(range(k),2)}
isbad=lambda t:any(p in t and q in t for p,q in MARK)
good=lambda P:all(isbad(t) for T in P[1] for t in T) and all(any(not isbad(t) for t in T) for T in P[2])
def ext(parts,H,W):
    a,b,c,d,e=W;n=sum(map(len,parts));p1,p2,q1,q2,q3=range(n,n+5)
    H=[h for h in H if set(h) not in ({a,b},{a,c},{d,e})]+[(a,p1),(a,q1),(p1,q1),(b,q2),(c,q2),(d,q3),(q3,p2),(p2,e)]
    return parts+[[p1,p2],[q1,q2,q3]],H,(c,b,q2,a,p1)
CONF=[{'a','q1'},{'p1','q1'},{'d','q3'},{'q3','p2'},{'p2','e'}];REN={'c':'a','b':'b','q2':'c','a':'d','p1':'e'}
def tr(T,useP,useQ):
    out=set()
    for t in T:
        for p in (['p1'],['p2']) if useP else ([],):
            for q in (['q1'],['q2'],['q3']) if useQ else ([],):
                s=set(t)|set(p)|set(q)
                if not any(c<=s for c in CONF): out.add(frozenset(REN[x] for x in s if x in REN))
    return frozenset(out)
def step(P):
    A,B,C=P
    return tr(A,1,1),{tr(T,1,1) for T in B}|{tr(A,0,1),tr(A,1,0)},{tr(T,1,1) for T in C}|{tr(T,0,1) for T in B}|{tr(T,1,0) for T in B}|{tr(A,0,0)}
G=(PARTS,H0,W0);P=profile(*G);print(len(PARTS),sum(map(len,PARTS)),good(P))
Q=P
for i in range(2):
    G=ext(*G);Q=step(Q);assert profile(*G)==Q;print('direct = transfer, k',len(G[0]),'N',sum(map(len,G[0])),good(Q),flush=True)
seen=[]
while P not in seen: assert good(P);seen.append(P);P=step(P)
print('profile',len(seen),'= profile',seen.index(P),'all good')
