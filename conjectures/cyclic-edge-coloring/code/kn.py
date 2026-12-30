import sys; from ext import *
def kn(n,t):
    # reuse solve but force all edges, D=n-1
    import itertools
    P=[(u,v) for u in range(n) for v in range(u+1,n)]; N=0; x={}
    for p in P:
        for c in range(t): N+=1; x[p,c]=N
    st={}
    for v in range(n):
        for c in range(t): N+=1; st[v,c]=N
    cl=[[st[0,0]]]
    for p in P: cl.append([x[p,c] for c in range(t)]); cl+= [[-x[p,c],-x[p,d]] for c in range(t) for d in range(c)]
    for v in range(n):
        In=[p for p in P if v in p]
        for c in range(t):
            for i in range(len(In)):
                for j in range(i): cl.append([-x[In[i],c],-x[In[j],c]])
            for k in range(n-1): cl.append([-st[v,c]]+[x[p,(c+k)%t] for p in In])
        cl.append([st[v,c] for c in range(t)]); cl+=[[-st[v,c],-st[v,d]] for c in range(t) for d in range(c)]
    for v in range(1,n-1): cl+=[[-st[v,c],-st[v+1,d]] for c in range(t) for d in range(c)]
    for c in range(t): cl.append([st[v,(c-k)%t] for v in range(n) for k in range(n-1)])
    with Cadical153(bootstrap_with=cl) as S:
        if not S.solve(): return None
        M=set(l for l in S.get_model() if l>0)
    return [(p[0],p[1],c) for (p,c),l in x.items() if l in M]
for n in map(int,sys.argv[1:]):
    t=2*n-3
    while True:
        E=kn(n,t)
        if E: check(n,t,E);break
        t-=1
    print("W_c(K_%d) ="%n,t,"; 2n-3 =",2*n-3,flush=True)
