import sys,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
def build(p,N):
    cl=[[1]]; nv=N; S=set()
    cov=[[] for _ in range(N)]
    for x in range(N):
        seen=set()
        for d in range(1,N):
            t=frozenset((x-i*d)%N for i in range(p)); S.add(t)
            u=frozenset((x-i*d)%N for i in range(1,p))
            if x in u or u in seen: continue
            seen.add(u); nv+=1; cov[x].append(nv)
            for y in u: cl.append([-nv,y+1])
    for t in S: cl.append([-(x+1) for x in t])
    for x in range(N): cl.append([x+1]+cov[x])
    return cl,nv
if __name__=="__main__":
    p=int(sys.argv[1]);lo=int(sys.argv[2]);hi=int(sys.argv[3])
    for N in range(lo,hi+1):
        cl,nv=build(p,N); out={}
        t0=time.time()
        with Cadical153(bootstrap_with=cl) as S: ok=S.solve()
        if ok:
          for s in range(p-1,N):
            c=CardEnc.equals(lits=list(range(1,N+1)),bound=s,top_id=nv,encoding=EncType.seqcounter)
            with Cadical153(bootstrap_with=cl+c.clauses) as S:
                if S.solve(): out[s]=[i for i in range(N) if S.get_model()[i]>0]
        print(N,out,round(time.time()-t0,1),flush=True)
