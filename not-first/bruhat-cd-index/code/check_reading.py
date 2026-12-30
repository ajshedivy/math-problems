"""Independent exact check: cd-index of a Bruhat interval vs dual stacked polytope.
Coxeter group elements = integer matrices of the reflection representation with a generalised
Cartan matrix (m=2,3,4,6,inf), Bruhat order via products of subwords of a reduced word."""
from itertools import combinations
from functools import lru_cache
import sys
def cartan(n,m):
    A=[[2 if i==j else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            if i!=j:
                k=m.get((min(i,j),max(i,j)),2)
                A[i][j]={2:0,3:-1,4:(-1 if i<j else -2),6:(-1 if i<j else -3),0:-2}[k]
    return A
def group(n,m):
    A=cartan(n,m)
    # s_i(alpha_j)=alpha_j-A[i][j]alpha_i ; column j = image of alpha_j
    S=[tuple(tuple((1 if r==j else 0)-(A[i][j] if r==i else 0) for j in range(n)) for r in range(n)) for i in range(n)]
    I=tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
    mul=lambda X,Y:tuple(tuple(sum(X[i][k]*Y[k][j] for k in range(n)) for j in range(n)) for i in range(n))
    def prod(w):
        X=I
        for i in w:X=mul(X,S[i])
        return X
    @lru_cache(None)
    def length(X):   # strip right descents: l(Xs_i)<l(X) iff X(alpha_i) negative
        l=0
        while X!=I:
            for i in range(n):
                if any(X[r][i]<0 for r in range(n)): X=mul(X,S[i]);l+=1;break
        return l
    return prod,length
def below(w,prod):
    return {prod([w[i] for i in c]) for r in range(len(w)+1) for c in combinations(range(len(w)),r)}
def redword(X,n,prod): raise NotImplementedError
def interval(u,v,prod,length):
    """elements of [u,v] with strict order; x<=y tested via reduced words that are subwords of v"""
    words={}
    for r in range(len(v)+1):
        for c in combinations(range(len(v)),r):
            w=[v[i] for i in c];X=prod(w)
            if length(X)==r: words.setdefault(X,w)
    U=prod(u);V=prod(v);assert length(U)==len(u) and length(V)==len(v)
    ideal={X:below(w,prod) for X,w in words.items()}
    el=[X for X in words if U in ideal[X]]
    assert U in el
    return el,(lambda x,y:x in ideal[y]),U,V
def flagf(el,le,rk,d):
    """f_S, S subset of ranks 1..d"""
    f={}
    lev={i:[x for x in el if rk(x)==i] for i in range(d+2)}
    def rec(S,x,start):
        f[S]=f.get(S,0)+1
    from collections import Counter
    for mask in range(1<<d):
        S=[i+1 for i in range(d) if mask>>i&1]
        cur=Counter()
        first=True
        for i in S:
            if first: cur=Counter({x:1 for x in lev[i]});first=False
            else:
                nx=Counter()
                for y in lev[i]:
                    t=sum(c for x,c in cur.items() if le(x,y))
                    if t:nx[y]=t
                cur=nx
        f[mask]=1 if not S else sum(cur.values())
    return f
def cdindex(f,d):
    """returns dict cd-word -> coefficient; checks that the ab-index really is a cd-polynomial"""
    h={}
    for S in range(1<<d):
        T=S;t=0
        while True:
            t+=(-1)**(bin(S).count('1')-bin(T).count('1'))*f[T]
            if T==0:break
            T=(T-1)&S
        h[S]=t
    P={''.join('b' if S>>i&1 else 'a' for i in range(d)):h[S] for S in h}
    def solve(P,d):
        if d==0:return {'':P['']}
        if d==1:
            assert P['a']==P['b'];return {'c':P['a']}
        # P = c*A + d*B, c=a+b, d=ab+ba:  aa..->A[a..], bb..->A[b..] ; ab x -> A[bx]+B[x]
        w=[k[1:] for k in P if k[0]=='a']
        A={}
        for x in w: A[x]=P[('a' if x[0]=='a' else 'b')+x]
        B={y:P['ab'+y]-A['b'+y] for y in {x[1:] for x in w}}
        for y in B: assert P['ba'+y]==A['a'+y]+B[y]
        r={'c'+k:c for k,c in solve(A,d-1).items()}
        r.update({'d'+k:c for k,c in solve(B,d-2).items()})
        return r
    return solve(P,d)
def polytope_cd(facets,d):
    F=set(facets);ch=True
    while ch:
        N={x&y for x in F for y in facets}|F;ch=len(N)>len(F);F=N
    F=sorted(F,key=len);allv=frozenset().union(*facets);rk={}
    for x in F: rk[x]=0 if not x else 1+max(rk[y] for y in rk if y<x)
    if frozenset() not in rk: raise ValueError
    rk[allv]=d+1
    return cdindex(flagf(list(rk),lambda x,y:x<=y,rk.get,d),d)
def dual_stacked(d,n):
    """facets (as vertex sets) of the simplex with n-d-1 successive vertex truncations"""
    fac=[frozenset(j for j in range(d+1) if j!=i) for i in range(d+1)];nxt=d+1
    for _ in range(n-d-1):
        V=max(frozenset().union(*fac))         # truncate newest vertex
        through=[i for i,F in enumerate(fac) if V in F];assert len(through)==d
        new=list(range(nxt,nxt+d));nxt+=d   # new[t] lies on all facets through V but through[t]
        for t,i in enumerate(through): fac[i]=(fac[i]-{V})|{new[s] for s in range(d) if s!=t}
        fac.append(frozenset(new))
    return polytope_cd(fac,d)
def check(n,m,v,u,show=True):
    prod,length=group(n,m);el,le,U,V=interval(u,v,prod,length);k=len(u);d=len(v)-k-1
    c=cdindex(flagf(el,le,lambda x:length(x)-k,d),d);b=dual_stacked(d,d+k+1)
    bad=[w for w in c if c[w]>b[w]]
    if show:
        print('v',v,'u',u,'d',d,'k',k,'size',len(el),'ranks',[sum(length(x)-k==i for x in el) for i in range(d+2)])
        print({w:(c[w],b[w]) for w in c},'VIOLATED at',bad)
    return bad
def dual_cyclic(d,n):
    """dual of the cyclic d-polytope with n vertices (Gale evenness)"""
    from itertools import combinations
    if n==d+1: return dual_stacked(d,n)
    F=[]
    for S in combinations(range(n),d):
        out=[i for i in range(n) if i not in S]
        if all(sum(1 for t in S if a<t<b)%2==0 for a,b in zip(out,out[1:])):F.append(S)
    return polytope_cd([frozenset(j for j,S in enumerate(F) if i in S) for i in range(n)],d)
if __name__=='__main__':
    L=lambda s:[int(x) for x in s]
    inf={(i,j):0 for i in range(5) for j in range(i+1,5)}      # 0 stands for m = infinity
    print('-- not violated'); check(5,inf,L('012340'),L('0'))
    print('-- Family 1: a1=0, a2=1 commute; b1,b2,b3=2,3,4')
    for ab in (0,3,4,6):
        m=dict(inf);m[0,1]=2
        for a in (0,1):
            for b in (2,3,4): m[a,b]=ab
        assert check(5,m,L('0123401'),L('01'))
    print('dual cyclic d=4, 7 facets',dual_cyclic(4,7))
    print('-- Family 2, k=1: universal Coxeter group of rank 4')
    assert check(4,{(i,j):0 for i in range(4) for j in range(i+1,4)},L('012301230'),[0])
