# connected graphs L (edges of H; adjacency=intersect), (P5,diamond)-free, containing a triangle, each vertex in <=r maximal cliques.
# excess X = sum over maximal cliques (|C|-2) [|C|>=3]  -  sum_v (r - #cliques at v).  avg degree of H <=2  <=> X<=0.
import sys,time
from pynauty import Graph,certificate
r=int(sys.argv[1]);N=int(sys.argv[2])
bits=lambda m:[i for i in range(m.bit_length()) if m>>i&1]
def cliques_in(A,N_):  # components of G[N_]; return list of masks or None if not disjoint cliques
    out=[];rem=N_
    while rem:
        v=(rem&-rem).bit_length()-1; c=(A[v]&N_)|1<<v
        for u in bits(c):
            if ((A[u]&N_)|1<<u)!=c: return None
        out.append(c);rem&=~c
    return out
def ok(A,S,n):
    cl=cliques_in(A,S)
    if cl is None or len(cl)>r: return False
    # new vertex x adj S; diamonds with x as non-centre: u in S, N(u)+x must be disjoint cliques
    for c in cl:
        for u in bits(c):
            # clique of c inside N(u): c\u must be a full component of N(u) or empty
            d=c&~(1<<u)
            if d:
                w=(d&-d).bit_length()-1
                if ((A[w]&A[u])|1<<w)!=d: return False
            else:
                k=cliques_in(A,A[u])
                if len(k)+1>r: return False
    # induced P5 with x as end: x-a-b-c-d ; as second: a-x-b-c-d ; as middle: a-b-x-c-d
    full=(1<<n)-1; NS=full&~S
    for a in bits(S):
        for b in bits(A[a]&NS):
            for c in bits(A[b]&NS&~A[a]&~(1<<a)):
                if A[c]&NS&~A[b]&~A[a]&~(1<<b): return False
    for b in bits(S):
        for c in bits(A[b]&NS):
            D=A[c]&NS&~A[b]&~(1<<b)
            if not D: continue
            Q=S&~A[b]&~A[c]&~(1<<b)
            if not Q: continue
            for d in bits(D):
                if Q&~A[d]: return False
    for b in bits(S):
        P=A[b]&NS
        if not P: continue
        for c in bits(S&~A[b]&((1<<b)-1)):
            R=A[c]&NS&~A[b]
            if not R: continue
            for a in bits(P&~A[c]):
                if R&~A[a]: return False
    return True
def excess(A,n):
    X=0
    for v in range(n):
        k=cliques_in(A,A[v]); X-=r-len(k)
        for c in k:
            s=bin(c).count('1')+1
            if s>=3 and (c&-c)>1<<v: X+=s-2
    return X
def cert(A,n): return certificate(Graph(n,adjacency_dict={i:bits(A[i]) for i in range(n)}))
lev={cert([6,5,3],3):(6,5,3)}
n=3;t=time.time()
while lev:
    xs=[(excess(A,n),A) for A in lev.values()]; m=max(xs)
    print(n,len(lev),"max excess",m[0],"ncount",sum(x[0]==m[0] for x in xs),[bits(a) for a in m[1]] if m[0]>=-1 else "",round(time.time()-t),flush=True)
    if n==N: break
    new={}
    for A in lev.values():
        # candidate S built incrementally: S disjoint union of cliques
        def rec(i,S):
            if i==n:
                if S and ok(A,S,n):
                    B=[A[j]|((S>>j&1)<<n) for j in range(n)]+[S]
                    c=cert(B,n+1)
                    if c not in new: new[c]=tuple(B)
                return
            rec(i+1,S)
            T=S|1<<i
            if cliques_in(A,T) is not None: rec(i+1,T)
        rec(0,0)
    lev=new;n+=1
