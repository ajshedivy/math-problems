# (1) smallest violation of 5.2 written out; (2) the 9-edge 12-point system H* and which "P4 + pendant" variants it avoids; (3) C5 blow-up for even r
import sys;M=sys.argv;sys.argv=['x','3','P5','1'];exec(open('enum_h.py').read().split("lev=[")[0])
def grow(r,forb,m,keep):
    lev=[((frozenset(range(r)),),r)]
    for _ in range(m-1):
        new={}
        for E,n in lev:
            deg=[sum(x in e for e in E) for x in range(n)]
            cand=[x for x in range(n) if deg[x]>1]+[min(x for x in e if deg[x]==1) for e in E if any(deg[x]==1 for x in e)]
            col=[set().union(*[e for e in E if x in e]) for x in range(n)]
            def rec(i,S):
                if S:
                    k=n+r-len(S);N=E+(frozenset(S)|frozenset(range(n,k)),);c=cert(N,k)
                    if c not in new: new[c]=(N,k) if all(contains(N,F) is None for F in forb) else None
                if len(S)<r:
                    for j in range(i,len(cand)):
                        if not any(cand[j] in col[y] for y in S): rec(j+1,S+[cand[j]])
            rec(0,[])
        lev=[v for v in new.values() if v]
    return [v for v in lev if keep(v)]
H=grow(3,[tri(3),path(5,3)],9,lambda v:v[1]==12)
print("H*: count",len(H),[sorted(e) for e in H[0][0]])
for at in range(9): print("  H* contains P4+pendant at x%d:"%(at+1),contains(H[0][0],pend(4,at)) is not None)
W=grow(3,[tri(3),pend(4,2)],10,lambda v:v[1]==13)
print("10 edges, 13 points, C3- and P4''-free:",len(W),[sorted(e) for e in W[0][0]])
for r in (4,6,8):
    h=r//2;L=[(i,a) for i in range(5) for a in range(h)]
    P=[(u,v) for u in L for v in L if (v[0]-u[0])%5==1]
    E=[frozenset(p for p in P if u in p) for u in L]
    print("C5 blow-up r",r,"n",len(P),"e",len(E),"uniform",{len(e) for e in E},"linear",linear(E),"C3",contains(E,tri(r)) is not None,"P5",contains(E,path(5,r)) is not None,"re=2n",r*len(E)==2*len(P))
