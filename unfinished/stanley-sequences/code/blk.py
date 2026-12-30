import sys,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
from chk import S0,nearmod
def solve(p,U,N,sizes_forbid):
    R=sorted(set(u%N for u in U)); n=len(R); idx={r:i for i,r in enumerate(R)}
    X=lambda r:idx[r]+1
    nv=n;P={}
    for i in range(n):
        for j in range(n):
            if i!=j: nv+=1;P[i,j]=nv
    cl=[]
    for i in range(n):
        for j in range(i+1,n): cl.append([P[i,j],P[j,i]]);cl.append([-P[i,j],-P[j,i]])
    for i in range(n):
        for j in range(n):
            if i==j: continue
            for k in range(n):
                if k!=i and k!=j: cl.append([-P[i,j],-P[j,k],P[i,k]])
    s=set(R); seen=set()
    for a in R:
        for d in range(1,N):
            t=frozenset((a+i*d)%N for i in range(p))
            if t<=s and t not in seen: seen.add(t); cl.append([-X(y) for y in t])
    for x in range(N):
        cv=[X(x)] if x in s else []
        for d in range(1,N):
            ap=[(x-(p-1-i)*d)%N for i in range(p-1)]
            if len(set(ap))<p-1 or x in ap or not all(y in s for y in ap): continue
            nv+=1;cv.append(nv)
            for y in ap: cl.append([-nv,X(y)])
            for i in range(p-2): cl.append([-nv,P[idx[ap[i]],idx[ap[i+1]]]])
        if not cv: return 'nocover'
        cl.append(cv)
    # forbid sizes
    with Cadical153(bootstrap_with=cl) as S:
        while True:
            if not S.solve(): return None
            m=set(l for l in S.get_model() if l>0)
            A=[r for r in R if X(r) in m]
            if len(A) not in sizes_forbid:
                ia=[idx[a] for a in A]
                rank=sorted(ia,key=lambda i:sum(1 for j in ia if j!=i and P[j,i] in m))
                L=[];prev=-1
                for i in rank:
                    r=R[i]
                    while r<=prev: r+=N
                    L.append(r);prev=r
                return [x-L[0] for x in L]
            # block this size via cardinality
            c=CardEnc.equals(lits=[X(r) for r in R],bound=len(A),top_id=nv,encoding=EncType.seqcounter)
            # add negation: easier -- add clause excluding exact model of memberships
            S.add_clause([-X(r) for r in A]+[X(r) for r in R if r not in A])
if __name__=="__main__":
    p=int(sys.argv[1]);k=int(sys.argv[2]);Ns=eval(sys.argv[3])
    U=S0(p,k); pw={(p-1)**i for i in range(12)}
    for N in Ns:
        t0=time.time();r=solve(p,U,N,pw)
        if isinstance(r,list): print('FOUND',N,len(r),r,nearmod(p,r,N),flush=True)
        else: print(N,r,round(time.time()-t0,1),flush=True)
