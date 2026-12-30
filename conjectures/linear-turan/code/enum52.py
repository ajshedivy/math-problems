# exhaustive: connected linear triple systems free of C3 and P4'' built edge by edge (every connected system has a non-cut edge order)
import time
from itertools import combinations
from pynauty import Graph,certificate
from check1 import spider,tri
def cert(E):
    V=sorted(set().union(*E)); ix={v:i+len(E) for i,v in enumerate(V)}
    return certificate(Graph(len(E)+len(V),adjacency_dict={i:[ix[v] for v in e] for i,e in enumerate(E)},vertex_coloring=[set(range(len(E))),set(range(len(E),len(E)+len(V)))]))
def ends(E): # spider test
    return spider(E)
E0=[frozenset((0,1,2))];lev={cert(E0):E0};e=1;t=time.time()
while lev and time.time()-t<400:
    vs=[len(set().union(*E)) for E in lev.values()]
    bad=[E for E in lev.values() if len(E)>len(set().union(*E))]
    hi=[E for E in lev.values() if max(sum(v in f for f in E) for v in set().union(*E))>=4 and 2*len(E)>=len(set().union(*E))]
    print("edges",e,"systems",len(lev),"min points",min(vs),"e>v:",len(bad),"deg>=4 with e>=v/2:",len(hi),round(time.time()-t),flush=True)
    new={}
    for E in lev.values():
        V=sorted(set().union(*E)); n=len(V)
        rel={v:i for i,v in enumerate(V)}; E=[frozenset(rel[v] for v in f) for f in E]
        for k in (1,2,3):
            for c in combinations(range(n),k):
                f=frozenset(list(c)+[n+i for i in range(3-k)])
                if any(len(f&g)>1 for g in E): continue
                F=E+[f]
                if tri(F) or spider(F): continue
                h=cert(F)
                if h not in new: new[h]=F
    lev=new;e+=1
