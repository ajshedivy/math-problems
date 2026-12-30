# k-factor: remove excess edges via max matching on the gadget graph (excess e_v = deg-k; choose subgraph with degree exactly e_v)
import sys,networkx as nx
f,k,out=sys.argv[1],int(sys.argv[2]),sys.argv[3]
E=[tuple(map(int,l.split())) for l in open(f)];n=max(map(max,E))+1
d=[0]*n
for a,b in E:d[a]+=1;d[b]+=1
x=[t-k for t in d];assert min(x)>=0
G=nx.Graph()
F=[(a,b) for a,b in E if x[a] and x[b]]
for v in range(n):
    for i in range(x[v]):G.add_node(("s",v,i))
for i,(a,b) in enumerate(F):
    G.add_edge(("p",i,a),("p",i,b))
    for j in range(x[a]):G.add_edge(("s",a,j),("p",i,a))
    for j in range(x[b]):G.add_edge(("s",b,j),("p",i,b))
M=nx.max_weight_matching(G,maxcardinality=True)
if 2*len(M)<G.number_of_nodes():print("no k-factor; excess",sum(x),"edges among excess",len(F),"unmatched",G.number_of_nodes()-2*len(M));sys.exit(1)
rm=set()
for u,w in M:
    for s,p in((u,w),(w,u)):
        if s[0]=="s":rm.add(F[p[1]])
R=[e for e in E if e not in rm]
g=[0]*n
for a,b in R:g[a]+=1;g[b]+=1
assert set(g)=={k}
open(out,"w").write("".join(f"{a} {b}\n" for a,b in R));print("k-regular",k,"n",n,"edges",len(R))
