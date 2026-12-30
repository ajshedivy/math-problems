import sys,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
# near-modular p-free mod N with linear order on residues (0 minimal); x_i membership vars 1..N, order P(i,j) vars
def build(p,N):
    cl=[[1]]; nv=N
    P={}
    for i in range(N):
        for j in range(N):
            if i!=j: nv+=1; P[i,j]=nv
    for i in range(N):
        for j in range(i+1,N): cl.append([P[i,j],P[j,i]]); cl.append([-P[i,j],-P[j,i]])
    for i in range(N):
        for j in range(N):
            if i==j: continue
            for k in range(N):
                if k in (i,j): continue
                cl.append([-P[i,j],-P[j,k],P[i,k]])
    for j in range(1,N): cl.append([P[0,j]])
    S=set()
    for a in range(N):
        for d in range(1,N):
            S.add(frozenset((a+i*d)%N for i in range(p)))
    for t in S:
        cl.append([-(x+1) for x in t])
    for x in range(N):
        cv=[x+1]
        for d in range(1,N):
            ap=[(x-(p-1-i)*d)%N for i in range(p-1)]  # x1..x_{p-1}
            if len(set(ap+[x]))<p: continue
            nv+=1; cv.append(nv)
            for y in ap: cl.append([-nv,y+1])
            for i in range(p-2): cl.append([-nv,P[ap[i],ap[i+1]]])
        cl.append(cv)
    return cl,nv,P
if __name__=="__main__":
    p=int(sys.argv[1]);Ns=eval(sys.argv[2])
    pw=[(p-1)**i for i in range(10)]
    for N in Ns:
        cl,nv,P=build(p,N);t0=time.time();out={}
        for s in range(p-1,N):
            c=CardEnc.equals(lits=list(range(1,N+1)),bound=s,top_id=nv,encoding=EncType.seqcounter)
            with Cadical153(bootstrap_with=cl+c.clauses) as S:
                if S.solve():
                    m=S.get_model(); A=[i for i in range(N) if m[i]>0]
                    A=sorted(A,key=lambda a,B=list(A):sum(1 for b in B if b!=a and m[P[b,a]-1]>0))
                    out[s]=A
        print(N,{s:out[s] for s in out},round(time.time()-t0,1),flush=True)
