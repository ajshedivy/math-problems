import sys,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
# modular p-free sets mod N: exact def (Moy 2.3/2.4)
def build(p,N):
    cl=[[1]]; nv=N
    v=lambda x:x%N+1
    S=set()
    for a in range(N):
        for d in range(1,N):
            t=frozenset((a+i*d)%N for i in range(p))
            S.add(t)
    for t in S: cl.append([-(x+1) for x in t])
    cov=[[] for _ in range(N)]
    for a in range(N):
        d=1
        while a+(p-2)*d<N:
            x=(a+(p-1)*d)%N
            nv+=1; cov[x].append(nv)
            for i in range(p-1): cl.append([-nv,a+i*d+1])
            d+=1
    for x in range(N): cl.append([x+1]+cov[x])
    return cl,nv
if __name__=="__main__":
    p=int(sys.argv[1]);lo=int(sys.argv[2]);hi=int(sys.argv[3]);T=float(sys.argv[4])
    for N in range(lo,hi+1):
        cl,nv=build(p,N); out={}
        for s in range(p-1,N):
            c=CardEnc.equals(lits=list(range(1,N+1)),bound=s,top_id=nv,encoding=EncType.seqcounter)
            with Cadical153(bootstrap_with=cl+c.clauses) as S:
                if S.solve(): out[s]=[i for i in range(N) if S.get_model()[i]>0]
        print(N,{k:out[k] for k in out},flush=True)
