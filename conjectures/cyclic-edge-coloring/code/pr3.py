import sys,networkx as nx,time,os
sys.path.insert(0,os.path.expanduser('~/b1'))
from pr import *
r=int(sys.argv[1]);tl=float(sys.argv[2]);T=time.time();cnt=0;h={};to=0
for l in sys.stdin:
    G=nx.from_graph6_bytes(l.strip().encode());k=p(G)
    if k is None: to+=1;continue
    a=solve(G,r,r*k-1,tl);cnt+=1;h[k]=h.get(k,0)+1
    if a is None:to+=1
    elif a:print("GAP p=",k,l.strip(),G.size(),list(G.edges()),a,flush=True)
    if time.time()-T>float(sys.argv[3]):print("budget");break
print("done",cnt,h,"timeouts",to,time.time()-T,flush=True)
