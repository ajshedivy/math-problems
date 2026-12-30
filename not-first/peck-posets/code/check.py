# independent brute-force check: definitions only, no use of the proof
import itertools
def closure(n,cov):
    lt=[0]*n
    for v in reversed(range(n)):  # labels are a linear extension
        for (a,b) in cov:
            if a==v: lt[v]|=1<<b|lt[b]
    return lt
def poly(n,lt):
    inc=[sum(1<<j for j in range(n) if j!=i and not lt[i]>>j&1 and not lt[j]>>i&1) for i in range(n)]
    c=[0]*(n+1)
    def rec(k,cand):
        c[k]+=1
        while cand:
            i=cand.bit_length()-1; cand^=1<<i; rec(k+1,cand&inc[i])
    rec(0,(1<<n)-1)
    while c[-1]==0:c.pop()
    return c
def ranks(n,cov):
    r=[None]*n
    for v in range(n):
        s={r[a]+1 for a,b in cov if b==v}; assert len(s)<=1; r[v]=s.pop() if s else 0
    mx=max(r); assert all(any(a==v for a,b in cov) or r[v]==mx for v in range(n))
    return [r.count(i) for i in range(mx+1)]
def maxk(n,lt,k):
    # max k-family = max set without a (k+1)-chain; min cost flow (Frank): max over flows; here via Greene-Kleitman dual:
    # max k-family = min over chain partitions sum min(k,|C|) -> computed as max weight by flow on k copies
    # k-family = k disjoint antichains: bipartite double cover matching of P x [k] ordered product (Saks): antichain in P x [k]
    N=n*k; adj=[[] for _ in range(N)]
    for i in range(n):
        for s in range(k):
            for t in range(s,k):
                if t>s: adj[i*k+s].append(i*k+t)
                for j in range(n):
                    if lt[i]>>j&1: adj[i*k+s].append(j*k+t)
    M=[-1]*N
    def aug(u,seen):
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                if M[v]<0 or aug(M[v],seen): M[v]=u; return True
        return False
    return N-sum(aug(u,set()) for u in range(N))
def tails(core_n,core_cov,mins,maxs,t):
    cov=[(i,i+1) for i in range(t-1)]+[(t-1,t+m) for m in mins]+[(a+t,b+t) for a,b in core_cov]
    o=t+core_n
    cov+=[(t+m,o) for m in maxs]+[(o+i,o+i+1) for i in range(t-1)]
    return core_n+2*t,cov
def boolean(k):
    els=sorted(range(1<<k),key=lambda s:(bin(s).count('1'),s)); ix={s:i for i,s in enumerate(els)}
    return 1<<k,[(ix[s],ix[s|1<<b]) for s in els for b in range(k) if not s>>b&1]
def distributive(n,lt):
    le=lambda a,b:a==b or lt[a]>>b&1
    meet=[[0]*n for _ in range(n)];join=[[0]*n for _ in range(n)]
    for a in range(n):
        for b in range(n):
            lo=[c for c in range(n) if le(c,a) and le(c,b)];m=[c for c in lo if all(le(d,c) for d in lo)];assert len(m)==1;meet[a][b]=m[0]
            up=[c for c in range(n) if le(a,c) and le(b,c)];m=[c for c in up if all(le(c,d) for d in up)];assert len(m)==1;join[a][b]=m[0]
    return all(meet[a][join[b][c]]==join[meet[a][b]][meet[a][c]] for a in range(n) for b in range(n) for c in range(n))
import sys; sys.setrecursionlimit(10000)
for name,(n,cov) in {'antichain4,t=3':tails(4,[],range(4),range(4),3),'antichain6,t=5':tails(6,[],range(6),range(6),5),
   'B3,t=17':tails(*boolean(3),[0],[7],17),'B4,t=20':tails(*boolean(4),[0],[15],20)}.items():
    lt=closure(n,cov); r=ranks(n,cov); c=poly(n,lt)
    assert r==r[::-1]; i=r.index(max(r)); assert all(r[j]<=r[j+1] for j in range(i)) and all(r[j]>=r[j+1] for j in range(i,len(r)-1))
    s=sorted(r,reverse=True); K=range(1,len(r)+1) if n<=20 else list(range(1,8))
    assert all(maxk(n,lt,k)==sum(s[:k]) for k in K)
    lc=all(c[i]**2>=c[i-1]*c[i+1] for i in range(1,len(c)-1)); d=[c[i+1]-c[i] for i in range(len(c)-1)]
    uni=not any(d[i]<0<d[j] for i in range(len(d)) for j in range(i+1,len(d)))
    print(name,'n',n,'ranks',r,'N',c,'log-concave',lc,'unimodal',uni,'k-families checked',list(K)[-1],'distributive lattice',distributive(n,lt) if name[0]=='B' else '-')
