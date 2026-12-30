import sys,time
from pysat.solvers import Cadical153, Glucose4
def build(p,N,K):
    cl=[[1]]; nv=N
    t={}
    for i in range(N):
        for k in range(1,K): nv+=1; t[i,k]=nv
        for k in range(1,K-1): cl.append([-t[i,k+1],t[i,k]])
    for k in range(1,K): cl.append([-t[0,k]])
    def T(i,k):
        if k<=0: return True
        if k>=K: return False
        return t[i,k]
    P={}
    def getP(i,j):
        nonlocal nv
        if (i,j) in P: return P[i,j]
        nv+=1; v=nv; P[i,j]=v
        for k in range(1,K):
            if i<j:  # lev_i<=lev_j : t_ik -> t_jk
                cl.append([-v,-t[i,k],t[j,k]])
            else:    # lev_j>=lev_i+1: t_{i,k-1} -> t_{j,k}
                a=T(i,k-1)
                if a is True: cl.append([-v,t[j,k]])
                else: cl.append([-v,-a,t[j,k]])
        if i>j and K==1: cl.append([-v])
        if i>j and K>1: cl.append([-v,-t[i,K-1]])
        return v
    S=set()
    for a in range(N):
        for d in range(1,N):
            S.add(frozenset((a+i*d)%N for i in range(p)))
    for s in S: cl.append([-(x+1) for x in s])
    for x in range(N):
        cv=[x+1]
        for d in range(1,N):
            ap=[(x-(p-1-i)*d)%N for i in range(p-1)]
            if len(set(ap))<p-1 or x in ap: continue
            nv+=1; cv.append(nv); w=nv
            for y in ap: cl.append([-w,y+1])
            for i in range(p-2): cl.append([-w,getP(ap[i],ap[i+1])])
        cl.append(cv)
    return cl,t
if __name__=="__main__":
    p=int(sys.argv[1]);Ns=eval(sys.argv[2]);K=int(sys.argv[3])
    for N in Ns:
        t0=time.time();cl,t=build(p,N,K)
        from threading import Timer
        TL=float(sys.argv[4]) if len(sys.argv)>4 else 1e9
        with Glucose4(bootstrap_with=cl) as S:
            tm=Timer(TL,lambda s:s.interrupt(),[S]);tm.start()
            r=S.solve_limited(expect_interrupt=True);tm.cancel(); A=None
            if r:
                m=set(l for l in S.get_model() if l>0)
                lev=lambda i:sum(1 for k in range(1,K) if t[i,k] in m)
                A=sorted([i for i in range(N) if (i+1) in m],key=lambda i:(lev(i),i))
                A=[i+N*lev(i) for i in A]
        print(N,r,len(A) if A else '',A,round(time.time()-t0,1),flush=True)
