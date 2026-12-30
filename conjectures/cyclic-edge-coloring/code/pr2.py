import sys,networkx as nx,time
sys.path.insert(0,'.')
from pr import *
print("K5",p(nx.complete_graph(5)),"C5",p(nx.cycle_graph(5)),"P9",p(nx.path_graph(9)),"Pet",p(nx.petersen_graph()),flush=True)
T=time.time();cnt=0;h={}
for l in sys.stdin:
    G=nx.from_graph6_bytes(l.strip().encode());k=p(G)
    if k is None: print("pTO",l.strip());continue
    a=solve(G,2,2*k-1,20);cnt+=1;h[k]=h.get(k,0)+1
    if a is None:print("p2TO",k,l.strip(),flush=True)
    elif a:print("GAP p=",k,l.strip(),G.size(),list(G.edges()),a,flush=True)
print("done",cnt,h,time.time()-T)
