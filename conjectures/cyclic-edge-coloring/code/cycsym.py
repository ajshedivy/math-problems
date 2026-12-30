import sys,itertools,time
from pysat.solvers import Cadical153
# n=m*a vertices, t=m*b colours; rotation (i,j)->(i,j+1), colour+b
def run(m,a,b,tf,out=True):
    n=m*a;t=m*b;V=range(n);sh=lambda v:(v//m)*m+(v%m+1)%m
    cnt=itertools.count(1);x={};e={}
    for u,v in itertools.combinations(V,2):
        for c in range(t):
            if (u,v,c) in x: continue
            k=next(cnt);p,q,d=u,v,c
            for _ in range(m):
                x[p,q,d]=x[q,p,d]=k;p,q,d=sh(p),sh(q),(d+b)%t
        if (u,v) not in e:
            k=next(cnt);p,q=u,v
            for _ in range(m): e[p,q]=e[q,p]=k;p,q=sh(p),sh(q)
    p={};s={}
    for i in range(a):
        for c in range(t):
            k=next(cnt);k2=next(cnt)
            for j in range(m): p[i*m+j,(c+j*b)%t]=k;s[i*m+j,(c+j*b)%t]=k2
    S=Cadical153();seen=set()
    def A(cl):
        cl=tuple(sorted(set(cl)))
        if cl in seen:return
        seen.add(cl);S.add_clause(cl)
    for u,v in itertools.combinations(V,2):
        A([-e[u,v]]+[x[u,v,c] for c in range(t)])
        for c in range(t):
            A([-x[u,v,c],e[u,v]])
            for d in range(c):A([-x[u,v,c],-x[u,v,d]])
    for i in range(a):
        v=i*m;nb=[u for u in V if u!=v]
        for c in range(t):
            A([-p[v,c]]+[x[v,u,c] for u in nb])
            for u in nb:A([-x[v,u,c],p[v,c]])
            for g,h in itertools.combinations(nb,2):A([-x[v,g,c],-x[v,h,c]])
            A([-p[v,c],p[v,(c-1)%t],s[v,c]])
            for d in range(c):A([-s[v,c],-s[v,d]])
        A([-p[v,c] for c in range(t)])
        # normalise start in [0,b): choose rep of orbit
        A([s[v,c] for c in range(b)])
    for c in range(b):A([p[v,c] for v in V])
    if tf:
        for g,h,k in itertools.combinations(V,3):A([-e[g,h],-e[h,k],-e[g,k]])
    A([s[0,0]])
    # order orbits by start
    for i in range(a-1):
        for c in range(b):
            for d in range(c):A([-s[i*m,c],-s[(i+1)*m,d]])
    t0=time.time();r=S.solve()
    print("m",m,"n",n,"t",t,"tf",tf,"SAT" if r else "UNSAT",round(time.time()-t0,1),flush=True)
    if r and out:
        M=set(l for l in S.get_model() if l>0)
        print([(u,v,c) for (u,v,c),k in x.items() if u<v and k in M],flush=True)
    return r
if __name__=="__main__":
    m,a,b,tf=map(int,sys.argv[1:5]);run(m,a,b,tf)
