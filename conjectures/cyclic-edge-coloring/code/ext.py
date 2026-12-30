# is there a graph on n vertices (max degree <= D) with a cyclic interval t-colouring? SAT over all graphs at once
import sys,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def solve(n,t,D,tl=None):
    cnt=[0]
    def nv(): cnt[0]+=1; return cnt[0]
    P=[(u,v) for u in range(n) for v in range(u+1,n)]
    x={(p,c):nv() for p in P for c in range(t)}
    X=lambda u,v,c:x[(min(u,v),max(u,v)),c]
    # arc of v: start s, length d. a[v][c]= colour c at v
    a=[[nv() for c in range(t)] for v in range(n)]
    st=[[nv() for c in range(t)] for v in range(n)]
    cl=[]
    for p in P:
        for c in range(t):
            for d in range(c): cl.append([-x[p,c],-x[p,d]])
    for v in range(n):
        for c in range(t):
            L=[X(u,v,c) for u in range(n) if u!=v]
            for l in L: cl.append([-l,a[v][c]])
            cl.append([-a[v][c]]+L)
            for i in range(len(L)):
                for j in range(i): cl.append([-L[i],-L[j]])
        # start: a[c] and not a[c-1] => st[c]; exactly one start; a subset of window
        cl.append(st[v][:])
        for c in range(t):
            for d in range(c): cl.append([-st[v][c],-st[v][d]])
            cl.append([-a[v][c],a[v][c-1],st[v][c]])
            cl.append([-st[v][c],a[v][c]])
            for k in range(D,t): cl.append([-st[v][c],-a[v][(c+k)%t]])
    for c in range(t):
        cl.append([a[v][c] for v in range(n)])
    # symmetry: starts non-decreasing in v; vertex 0 starts at 0
    cl.append([st[0][0]])
    for v in range(1,n-1):
        for c in range(t):
            for d in range(c): cl.append([-st[v][c],-st[v+1][d]])
    with Cadical153(bootstrap_with=cl) as S:
        r=S.solve()
        if not r: return None
        M=set(l for l in S.get_model() if l>0)
    return [(p[0],p[1],c) for (p,c),l in x.items() if l in M]
def check(n,t,E):
    assert {c for _,_,c in E}==set(range(t)) and len({(u,v) for u,v,_ in E})==len(E)
    for v in range(n):
        S=[c for u,w,c in E if v in(u,w)]; assert len(S)==len(set(S))
        assert any(set(S)=={(a+i)%t for i in range(len(S))} for a in range(t))
if __name__=="__main__":
    D=int(sys.argv[1])
    for n in range(int(sys.argv[2]),int(sys.argv[3])+1):
        dd=min(D,n-1); t=min(2*n*(dd-1)//dd,2*n-3); t0=time.time(); 
        while True:
            E=solve(n,t,dd)
            if E: check(n,t,E); break
            t-=1
        print("D",D,"n",n,"max t",t,"bound",2*n*(dd-1)//dd,round(time.time()-t0,1),E if n<=9 else "",flush=True)
