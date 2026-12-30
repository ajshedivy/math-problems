import sys,itertools,time
from pysat.solvers import Cadical153
def parts(N,k,mx=None):
    if k==0:
        if N==0: yield ()
        return
    for a in range(min(N-(k-1),mx or N),0,-1):
        for p in parts(N-a,k-1,a): yield (a,)+p
def solve(k,r,N,sz,tl=None):
    pt=[i for i,a in enumerate(sz) for _ in range(a)];s=Cadical153();c=itertools.count(1);e={}
    for i in range(N):
        for j in range(i):
            if pt[i]!=pt[j]: e[i,j]=e[j,i]=next(c)
    trans=lambda m:[S for S in itertools.combinations(range(N),m) if len({pt[x] for x in S})==m]
    for S in trans(r): s.add_clause([-e[a,b] for a,b in itertools.combinations(S,2)])
    y={}
    T=trans(r-1)
    for S in T:
        v=y[S]=next(c)
        for a,b in itertools.combinations(S,2): s.add_clause([-v,e[a,b]])
    for P in itertools.combinations(range(k),2): s.add_clause([y[S] for S in T if not any(pt[x] in P for x in S)])
    # symmetry: vertices inside a part ordered by adjacency to vertex 0-part? (skip)
    r_=s.solve();m=None
    if r_:
        M=set(l for l in s.get_model() if l>0);m=[(i,j) for i in range(N) for j in range(i) if (i,j) in e and e[i,j] in M]
    s.delete();return r_,m
k,r,N=map(int,sys.argv[1:4])
for sz in parts(N,k):
    t=time.time();x,m=solve(k,r,N,sz);print(k,r,N,sz,x,round(time.time()-t,1),flush=True)
    if x: print(m);break
