# exhaustive list of connected linear r-graphs avoiding C3 and a second system, grown one edge at a time; exact max of e/n
import sys;sys.path.insert(0,'.')
from embed import *
import igraph
r=int(sys.argv[1]);which=sys.argv[2];M=int(sys.argv[3])
forb=[tri(r),path(5,r) if which=='P5' else pend(4,2,r)]
def cert(E,n):
    m=len(E);g=igraph.Graph(n=n+m,edges=[(x,n+i) for i,e in enumerate(E) for x in e])
    p=g.canonical_permutation(color=[0]*n+[1]*m)
    q=[0]*(n+m)
    for i,x in enumerate(p): q[x]=i
    p=q
    return (n,m,tuple(sorted((p[x],p[n+i]) for i,e in enumerate(E) for x in e)))
lev=[(tuple([frozenset(range(r))]),r)]
for m in range(1,M+1):
    best=min(n for _,n in lev); w=[E for E,n in lev if n==best]
    # violations of the claimed bound: r=3,P4'': e<=n ; P5: r*e<=2n (r>=4)
    viol=sum((m>n) if which!='P5' else (r*m>2*n) for _,n in lev); eq=sum((m==n) if which!='P5' else (r*m==2*n) for _,n in lev)
    print(f"r={r} {which} e={m} systems={len(lev)} min_n={best} violations={viol} equalities={eq}",*(['e/n=%.4f'%(m/best)]),flush=True)
    if m==M:break
    new={}
    for E,n in lev:
        deg=[0]*n
        for e in E:
            for x in e:deg[x]+=1
        cand=[x for x in range(n) if deg[x]>1]+[min(x for x in e if deg[x]==1) for e in E if any(deg[x]==1 for x in e)]
        col=[set() for _ in range(n)]
        for e in E:
            for x in e:col[x]|=e
        def rec(i,S):
            if S:
                k=n+r-len(S);e=frozenset(S)|frozenset(range(n,k));N=E+(e,)
                c=cert(N,k)
                if c not in new: new[c]=(N,k) if all(contains(N,F) is None for F in forb) else None
            if len(S)<r:
                for j in range(i,len(cand)):
                    if not any(cand[j] in col[y] for y in S): rec(j+1,S+[cand[j]])
        rec(0,[])
    lev=[v for v in new.values() if v]
