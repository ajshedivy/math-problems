import sys,itertools,time
from pysat.solvers import Cadical153
# exists graph on n vertices (triangle-free if tf) with cyclic interval t-colouring using all t colours?
def run(n,t,tf,tl):
    cnt=itertools.count(1);V=range(n)
    x={}
    for u,v in itertools.combinations(V,2):
        for c in range(t): x[u,v,c]=x[v,u,c]=next(cnt)
    e={}
    for u,v in itertools.combinations(V,2): e[u,v]=e[v,u]=next(cnt)
    p={(v,c):next(cnt) for v in V for c in range(t)}
    s={(v,c):next(cnt) for v in V for c in range(t)} # start of arc
    S=Cadical153();A=S.add_clause
    for u,v in itertools.combinations(V,2):
        A([-e[u,v]]+[x[u,v,c] for c in range(t)])
        for c in range(t):
            A([-x[u,v,c],e[u,v]])
            for d in range(c): A([-x[u,v,c],-x[u,v,d]])
    for v in V:
        for c in range(t):
            nb=[u for u in V if u!=v]
            A([-p[v,c]]+[x[v,u,c] for u in nb])
            for u in nb:A([-x[v,u,c],p[v,c]])
            for a,b in itertools.combinations(nb,2):A([-x[v,a,c],-x[v,b,c]])
            A([-p[v,c],p[v,(c-1)%t],s[v,c]])
            for d in range(c):A([-s[v,c],-s[v,d]])
    for c in range(t):A([p[v,c] for v in V])
    if tf:
        for a,b,c in itertools.combinations(V,3):A([-e[a,b],-e[b,c],-e[a,c]])
    # symmetry: edge 01 colour 0, vertex 0 arc starts at 0
    A([x[0,1,0]]);A([s[0,0]]);A([p[0,0]]);A([-p[0,t-1]])
    from threading import Timer
    T=Timer(tl,lambda:S.interrupt());
    t0=time.time();T.start();
    try:r=S.solve_limited(expect_interrupt=True)
    except NotImplementedError:
        T.cancel();r=S.solve()
    T.cancel()
    print("n",n,"t",t,"tf",tf,{True:"SAT",False:"UNSAT",None:"?"}[r],round(time.time()-t0,1),flush=True)
    if r:
        M=set(l for l in S.get_model() if l>0)
        print([(u,v,c) for (u,v,c),k in x.items() if u<v and k in M],flush=True)
    return r
if __name__=="__main__":
    n,t,tf=map(int,sys.argv[1:4]);run(n,t,tf,1e9)
