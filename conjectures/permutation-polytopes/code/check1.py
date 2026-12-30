# exact checks for G=Z2^s x Z3^t, orbits = pairs (i,j) of size 6
import itertools,sys,numpy as np
from math import factorial
p=10007
def rank(M):
    M=np.array(M,dtype=np.int64)%p; r=0
    for c in range(M.shape[1]):
        nz=np.nonzero(M[r:,c])[0]
        if len(nz)==0: continue
        k=r+nz[0]; M[[r,k]]=M[[k,r]]
        M[r]=M[r]*pow(int(M[r,c]),-1,p)%p
        o=np.nonzero(M[:,c])[0]; o=o[o!=r]
        M[o]=(M[o]-np.outer(M[o,c],M[r]))%p
        r+=1
        if r==M.shape[0]: break
    return r
def splits(s,t):
    """all f with each x-fibre / y-fibre depending on <=1 coordinate, by backtracking over y"""
    Xs=list(itertools.product(range(2),repeat=s)); Ys=list(itertools.product(range(3),repeat=t))
    cx={tuple([c]*len(Xs)) for c in(0,1)}|{tuple(x[i]^c for x in Xs) for i in range(s) for c in(0,1)}
    cx=np.array(sorted(cx),dtype=np.int8)
    cy={tuple([c]*len(Ys)) for c in(0,1)}|{tuple(int(y[j] in S) for y in Ys) for j in range(t) for S in [(0,),(1,),(2,),(0,1),(0,2),(1,2)]}
    cy=np.array(sorted(cy),dtype=np.int8)
    out=[]
    def rec(k,alive,rows):
        if k==len(Ys): out.append(np.array(rows).T.copy()); return   # [x][y]
        for g in cx:
            al=alive&(cy[None,:,k]==g[:,None])
            if al.any(1).all(): rec(k+1,al,rows+[g])
    rec(0,np.ones((len(Xs),len(cy)),bool),[])
    return Xs,Ys,out
def main(s,t):
    Xs,Ys,F=splits(s,t); P=[(x,y) for x in Xs for y in Ys]; N=len(P)
    B=[[1]*N]+[[x[i] for x,y in P] for i in range(s)]+[[int(y[j]==b) for x,y in P] for j in range(t) for b in(1,2)]\
      +[[x[i]*(y[j]==b) for x,y in P] for i in range(s) for j in range(t) for b in(1,2)]
    B=np.array(B); d=rank(B)-1
    perm=np.array([[int(x[i]==a and y[j]==b) for x,y in P] for i in range(s) for j in range(t) for a in(0,1) for b in range(3)])
    dd=rank(np.vstack([np.ones(N,int),perm]))-1
    print("s,t",s,t,"d",d,dd,"n",6*s*t,"2d",2*d,"splits",len(F))
    assert d==dd==2*s*t+s+2*t
    from collections import Counter
    C=Counter(); g3=[];g2=[]
    notV=0
    # membership in V: residual test through a basis of the orthogonal complement (random functionals)
    for f in F:
        v=f.reshape(-1); m=int(v.sum())
        if m in(0,N): continue
        ker=d+1-rank(B[:,v==1]); C[(m*6/N,ker)]+=1
        if m*3==N and ker==2*s+2: g3.append(v)
        if m*2==N and ker==2*t+1: g2.append(v)
    for f in F[::max(1,len(F)//300)]:
        if rank(np.vstack([B,f.reshape(1,-1)]))!=d+1: notV+=1
    print("(6*density,codim+?)",sorted(C.items())); print("sampled splits not in V:",notV)
    e3={tuple(int(y[j]==b) for x,y in P) for j in range(t) for b in range(3)}
    e2={tuple(int(x[i]==a) for x,y in P) for i in range(s) for a in(0,1)}
    print("canonical y-faces ok",{tuple(map(int,v)) for v in g3}==e3,"x-faces ok",{tuple(map(int,v)) for v in g2}==e2,flush=True)
if __name__=="__main__": main(int(sys.argv[1]),int(sys.argv[2]))
