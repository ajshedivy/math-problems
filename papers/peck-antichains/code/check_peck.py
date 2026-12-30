# Checks every example of the paper from the cover relations only.  python3 check_peck.py
from itertools import combinations
def closure(n,cov):
    up=[0]*n
    for v in range(n-1,-1,-1):
        for a,b in cov:
            assert a<b
            if a==v: up[v]|=1<<b|up[b]
    return up
def antichains(n,up):
    """coefficients of N, by deleting one element x at a time: N(X)=N(X-x)+x*N(X minus everything comparable to x)"""
    dn=[sum(1<<a for a in range(n) if up[a]>>v&1) for v in range(n)]
    memo={0:(1,)}
    def N(X):
        if X in memo: return memo[X]
        v=X.bit_length()-1; Y=X&~(1<<v); p=list(N(Y)); q=N(Y&~up[v]&~dn[v]); p+= [0]*(len(q)+1-len(p))
        for i,c in enumerate(q): p[i+1]+=c
        memo[X]=tuple(p); return memo[X]
    return list(N((1<<n)-1))
def ranks(n,cov,up):
    r=[0]*n
    for v in range(n):
        s={r[a]+1 for a,b in cov if b==v}; assert len(s)<=1; r[v]=max(s,default=0)
    for a,b in cov: assert not any(up[a]>>c&1 and up[c]>>b&1 for c in range(n))      # real covers
    assert all(up[v] or r[v]==max(r) for v in range(n))                               # graded
    return r
def tailed(n,cov,t):
    mins=[v for v in range(n) if all(b!=v for a,b in cov)]; maxs=[v for v in range(n) if all(a!=v for a,b in cov)]
    N=n+2*t; c=[(i,i+1) for i in range(t-1)]+[(t-1,t+m) for m in mins]+[(a+t,b+t) for a,b in cov]
    return N,c+[(t+m,t+n) for m in maxs]+[(t+n+i,t+n+i+1) for i in range(t-1)]
def boole(k):
    E=sorted((frozenset(s) for r in range(k+1) for s in combinations(range(1,k+1),r)),key=lambda s:(len(s),sorted(s)))
    return E,[(E.index(s),E.index(s|{x})) for s in E for x in range(1,k+1) if x not in s]
SCD={3:"0 1 12 123|2 23|3 13",4:"0 1 12 123 1234|2 23 234|3 34 134|4 14 124|13|24"}
def distributive(n,up):
    le=lambda a,b:a==b or up[a]>>b&1
    def ext(S,rel):
        m=[c for c in S if all(rel(c,d) for d in S)]; assert len(m)==1; return m[0]
    J=[[ext([c for c in range(n) if le(a,c) and le(b,c)],le) for b in range(n)] for a in range(n)]
    M=[[ext([c for c in range(n) if le(c,a) and le(c,b)],lambda x,y:le(y,x)) for b in range(n)] for a in range(n)]
    return all(M[a][J[b][c]]==J[M[a][b]][M[a][c]] for a in range(n) for b in range(n) for c in range(n))
def examine(name,n,cov,chains,dist=False):
    up=closure(n,cov); rk=ranks(n,cov,up); W=[rk.count(i) for i in range(max(rk)+1)]
    assert W==W[::-1] and all(W[i]<=W[i+1] for i in range((len(W)-1)//2))
    assert sorted(v for c in chains for v in c)==list(range(n))                        # partition into chains
    assert all(up[a]>>b&1 for c in chains for a,b in zip(c,c[1:]))
    s=sorted(W,reverse=True)
    for k in range(1,len(W)+1): assert sum(s[:k])==sum(min(k,len(c)) for c in chains) # upper bound = k largest ranks, every k
    c=antichains(n,up)
    while not c[-1]: c.pop()
    lc=[i for i in range(1,len(c)-1) if c[i]**2<c[i-1]*c[i+1]]
    valley=[i for i in range(len(c)) if max(c[:i],default=0)>c[i]<max(c[i+1:],default=0)]
    print(f"{name}: n={n} N={c} log-concavity fails at {lc} valley at {valley} Peck: yes"+(f" distributive: {distributive(n,up)}" if dist else ""))
    return lc,valley
def anti(s,r):
    n,c=tailed(s,[],r); return n,c,[list(range(r+1))+list(range(r+s,n))]+[[r+i] for i in range(1,s)]
def bool_t(k,t):
    E,cov=boole(k); n,c=tailed(len(E),cov,t); name=lambda w:frozenset(map(int,w)) if w!='0' else frozenset()
    ch=[[t+E.index(name(w)) for w in part.split()] for part in SCD[k].split('|')]
    ch[0]=list(range(t))+ch[0]+list(range(t+len(E),n)); return n,c,ch
if __name__=='__main__':
    for s,r in ((4,2),(4,3),(6,4),(6,5)): examine(f"P(r={r},s={s})",*anti(s,r))
    for k,t in ((3,16),(3,17),(4,15),(4,16),(4,19),(4,20)): examine(f"B_{k}[{t}]",*bool_t(k,t),dist=True)
    # the smallest member of the family P(r,s) failing log-concavity / unimodality (r<=60, s<=12), by the formula
    from math import comb
    def N(r,s): return [1,s+2*r]+[comb(s,i) for i in range(2,s+1)]
    L=[(s+2*r,r,s) for s in range(1,13) for r in range(1,61) if any(N(r,s)[i]**2<N(r,s)[i-1]*N(r,s)[i+1] for i in range(1,s))]
    U=[(s+2*r,r,s) for s in range(1,13) for r in range(1,61) if any(max(N(r,s)[:i])>N(r,s)[i]<max(N(r,s)[i+1:]) for i in range(1,s))]
    print('smallest in the family (size,r,s): not log-concave',sorted(L)[:3],' not unimodal',sorted(U)[:3])
