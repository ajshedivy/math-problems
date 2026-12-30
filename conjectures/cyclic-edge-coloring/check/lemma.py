# Own test of the proof: build strips of the infinite cover from colourings found by wc_sat.color, plus random interval-coloured graphs;
# enumerate ALL shortest lo->hi edge paths, take lexicographically least, assert each numbered claim; check cover axioms.
import sys,random
from collections import defaultdict
sys.path.insert(0,'.')
from wc_sat import g6,color,tf
def strip(n,E,col,t,N):
    at=[{} for _ in range(n)]
    for e,(u,v) in enumerate(E): at[u][col[e]]=e; at[v][col[e]]=e
    a=[next(s for s in range(t) if all((s+k)%t in at[v] for k in range(len(at[v])))) for v in range(n)]
    H={}
    for (u,v),c in zip(E,col):
        for C in range(1,N*t+1):
            if C%t==c:
                p=((u,(C-a[u])//t),(v,(C-a[v])//t)); assert p not in H; H[p]=C
    assert set(H.values())==set(range(1,N*t+1))
    for v in range(n): assert len({x for p in H for x in p if x[0]==v})<=N+1
    return H
def check(H,trif,D):
    adj=defaultdict(dict)
    for (u,v),c in H.items(): adj[u][v]=c; adj[v][u]=c
    seen=set(); tot=0
    for r in list(adj):
        if r in seen: continue
        comp={r}; st=[r]
        while st:
            for w in adj[st.pop()]:
                if w not in comp: comp.add(w); st.append(w)
        seen|=comp
        for v in comp:
            s=sorted(adj[v].values()); assert s==list(range(s[0],s[0]+len(s)))
        cs={c for v in comp for c in adj[v].values()}; lo,hi=min(cs),max(cs); L=len(cs); assert L==hi-lo+1
        cur=[((lo,),(u,v)) for u in comp for v in adj[u] if adj[u][v]==lo]
        while True:
            fin=[q for q in cur if q[0][-1]==hi]
            if fin: break
            best={}                       # least sequence per directed last edge (shortest walks are paths here)
            for s,p in cur:
                for w,c in adj[p[-1]].items():
                    if w not in p:
                        q=(s+(c,),p+(w,)); k=(p[-1],w)
                        if k not in best or q<best[k]: best[k]=q
            cur=list(best.values())
        s,p=min(fin); k=len(s); assert L-1<=(k-1)*(D-1)
        use=defaultdict(list); onpath=0
        for x in range(lo,hi+1):
            if x in s: continue
            i=next(i for i in range(1,k) if s[i-1]<x<s[i]); w=next(w for w,c in adj[p[i]].items() if c==x)
            if w in p: assert not trif and i==2 and w==p[0]; onpath+=1
            else: use[w].append(i)
        assert onpath<=1
        for w,l in use.items(): assert len(l)==1 or (not trif and len(l)==2 and abs(l[0]-l[1])==1)
        n=len(comp); assert L<=(n-1 if trif else 2*n-k-1); assert L*D<=(D-1)*(2*n-2)+1
        tot+=L
    return tot
if __name__=="__main__":
    k=0; random.seed(int(sys.argv[1]))
    for l in sys.stdin:
        n,E=g6(l.strip()); f=tf(n,E); D=max(sum(v in e for e in E) for v in range(n))
        if D<2: continue
        for t in range(D,min(len(E),2*n)+1):
            c=color(n,E,t)
            if c:
                for N in (1,4): assert check(strip(n,E,c,t,N),f,D)>=N*t
                k+=1
    print("colourings checked",k)
