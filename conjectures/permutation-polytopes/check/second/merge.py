import pickle, networkx as nx
from collections import Counter
from networkx.algorithms.isomorphism import GraphMatcher
import collections
nm=lambda a,b:a['t']==b['t']
def inc(n,F):
    G=nx.Graph(); [G.add_node(('v',v),t=0) for v in range(n)]
    for k,f in enumerate(F):
        G.add_node(('f',k),t=1); [G.add_edge(('f',k),('v',v)) for v in f]
    return G
def lattice_f(F):
    F=[frozenset(f) for f in F]; L=set(F); 
    while True:
        N={a&f for a in L for f in F}-L
        if not N: break
        L|=N
    return L
def fvec(F):
    L=sorted(lattice_f(F),key=len); rk={}
    for a in L: rk[a]=max([rk[b]+1 for b in L if b<a] or [-1])
    return [v for k,v in sorted(Counter(rk.values()).items()) if k>=0]
Q1=[[0,1,2,3,4],[1,2,3,4,5],[0,1,2,5],[1,3,5,6],[0,1,3,6],[0,1,5,6],[0,2,5,6],[2,4,5,6],[0,2,4,6],[3,4,5,6],[0,3,4,6]]
Q2=[[0,1,2,3,4,5],[2,4,5,6],[1,3,5,6],[1,2,5,6],[0,1,2,6],[0,1,3,7],[0,1,6,7],[0,2,6,7],[0,2,4,7],[0,3,4,7],[2,4,6,7],[1,3,6,7],[3,5,6,7],[4,5,6,7],[3,4,5,7]]
for nme,Q,n in(("Q1",Q1,7),("Q2",Q2,8)):
    L=lattice_f(Q); V=frozenset(range(n)); print(nme,"f-vector",fvec(Q))
    S=[a for a in L if a and V-a in L]; E=[a for a in L if len(a)==2]
    bad=[(sorted(e),x) for e in E for x in V-e if not any(x in a and not(e&a) for a in S)]
    print("  splittings",len(S)//2,"edge/vertex pairs no splitting separates (each contradicts Lemma 2):",bad)
all_=[]; tot=Counter(); g=0; sk=[]
for p in range(4):
    four,types,wed,bad,ng,skipped,tr=pickle.load(open(f"res{p}.pkl","rb")); g+=ng; sk+=skipped
    for key,c in four.items():
        G=types[key[:3]][key[3]]
        for i,(H,k2) in enumerate(all_):
            if k2[:3]==key[:3] and GraphMatcher(G,H,node_match=nm).is_isomorphic(): tot[i]+=c; break
        else: all_.append((G,key)); tot[len(all_)-1]+=c
print("groups",g,"skipped (n,order,dim)",len(sk)); print("distinct non-simplex 4-dim face types:",len(all_))
for i,(G,k) in enumerate(all_):
    fs=[[v[1] for v in G[f]] for f in G if f[0]=='f']; hit=[n for n,Q,m in(("Q1",Q1,7),("Q2",Q2,8)) if len(Q)==len(fs) and m==k[0] and GraphMatcher(G,inc(m,Q),node_match=nm).is_isomorphic()]
    print("  f-vector",fvec(fs),"count",tot[i],hit)
