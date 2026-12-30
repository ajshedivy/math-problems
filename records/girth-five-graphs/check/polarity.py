"""Polarity graphs ER_q: C4-free, so triangles are edge-disjoint; best triangle-free subgraph on S has e(S)-t(S) edges.
Greedy deletion by smallest loss, for q=13 and 16 (and 17)."""
import sys
def field(q):
    if q in(11,13,17): return (lambda a,b:(a+b)%q),(lambda a,b:a*b%q)
    def mul(a,b):
        r=0
        while b:
            if b&1:r^=a
            a<<=1
            if a&16:a^=19
            b>>=1
        return r
    return (lambda a,b:a^b),mul
for q in (13,16,17):
    add,mul=field(q); P=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,a) for a in range(q)]+[(0,0,1)]
    N=len(P); A=[set() for _ in P]
    for i in range(N):
        for j in range(i):
            s=0
            for x,y in zip(P[i],P[j]): s=add(s,mul(x,y))
            if s==0:A[i].add(j);A[j].add(i)
    S=set(range(N)); tri=lambda v:sum(1 for a in A[v] for b in A[v] if a<b and b in A[a])
    m=sum(map(len,A))//2; t=sum(map(tri,range(N)))//3; f=m-t; print('q',q,'N',N,'edges',m,'triangles',t,'triangle-free',f)
    out={}
    while N>=164:
        out[N]=f
        v=min(S,key=lambda v:(len(A[v])-tri(v))); f-=len(A[v])-tri(v); S.discard(v)
        for u in A[v]:A[u].discard(v)
        A[v]=set(); N-=1
    print({n:out[n] for n in (164,170,177,189,209,215,220,242) if n in out},flush=True)
