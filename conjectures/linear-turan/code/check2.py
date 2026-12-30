# Exact checker 2 (independent of check1): test EVERY k-subset of edges for isomorphism with the forbidden configuration
import networkx as nx
from itertools import combinations
def inc(E):
    G=nx.Graph()
    for i,e in enumerate(E):
        G.add_node(('E',i),t=1)
        for v in e: G.add_node(('V',v),t=0); G.add_edge(('E',i),('V',v))
    return G
def fill(F,r):
    c=1000;o=[]
    for f in F:
        f=list(f)
        while len(f)<r: f.append(c); c+=1
        o.append(f)
    return o
def contains(E,F):
    H=inc(F); nv=len({v for f in F for v in f}); n=0
    for S in combinations(E,len(F)):
        n+=1
        if len({v for f in S for v in f})!=nv: continue
        if nx.is_isomorphic(inc(S),H,node_match=lambda a,b:a['t']==b['t']): return True,n
    return False,n
P5=[(1,2),(2,3),(3,4),(4,5),(5,)]; C3=[(1,2),(2,3),(3,1)]
S=[(1,2,3),(3,4,5),(5,6,7),(7,8,9),(3,10,11)]
for r in (3,4,5):
    G=[[r*i+j for j in range(r)] for i in range(r)]+[[r*i+j for i in range(r)] for j in range(r)]
    print("grid",r,len({v for e in G for v in e}),len(G),"C3",contains(G,fill(C3,r)),"P5",contains(G,fill(P5,r)),flush=True)
b=lambda x,y:((x>>0&1)*(y>>1&1)^(x>>1&1)*(y>>0&1)^(x>>2&1)*(y>>3&1)^(x>>3&1)*(y>>2&1))
Q=sorted({tuple(sorted((x,y,x^y))) for x in range(1,16) for y in range(1,16) if x!=y and b(x,y)==0})
print("GQ points",len({v for e in Q for v in e}),"triples",len(Q),"linear",all(len(set(a)&set(c))<=1 for a,c in combinations(Q,2)),"C3",contains(Q,C3),"P4''",contains(Q,S)); print("controls",contains(S,S),contains(fill(P5,3),fill(P5,3)))
print(Q)
