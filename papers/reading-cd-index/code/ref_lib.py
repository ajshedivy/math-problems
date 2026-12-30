"""Referee's checks, sharing no code with the other programs.
Universal / right-angled groups: normal forms of words (cancel equal letters that commute together, then lexicographic form).
Symmetric groups: one-line permutations, Bruhat covers by transpositions.
cd-index: expand every cd-word into ab-words and solve against flag h-numbers read off by a triangular elimination, then re-check all 2^d."""
import sys, random, itertools
from math import comb
from functools import lru_cache
@lru_cache(None)
def cdwords(d):
    if d<0: return []
    if d==0: return ['']
    return ['c'+w for w in cdwords(d-1)]+['d'+w for w in cdwords(d-2)]
@lru_cache(None)
def expand(w):
    r={'':1}
    for ch in w:
        n={}
        for x,c in r.items():
            for y in (['a','b'] if ch=='c' else ['ab','ba']): n[x+y]=n.get(x+y,0)+c
        r=n
    return r
def cd_from_flags(f,d):
    h=dict(f)
    for i in range(1,d+1):
        for S in list(h):
            if i in S: h[S]-=h[S-{i}]
    H={''.join('b' if i in S else 'a' for i in range(1,d+1)):c for S,c in h.items()}
    # leading word = lexicographically least word of the expansion: d->'ab', c->'a'. cd-words ordered so the elimination is triangular
    lead={w:w.replace('d','ab').replace('c','a') for w in cdwords(d)}
    res={}; R=dict(H)
    for w in sorted(cdwords(d),key=lambda w:lead[w]):
        c=R[lead[w]]; res[w]=c
        for x,m in expand(w).items(): R[x]-=c*m
    assert not any(R.values()),'not a cd-polynomial'
    return res
def subsets(d):
    for r in range(d+1):
        for S in itertools.combinations(range(1,d+1),r): yield frozenset(S)
def flags_graded(levels,down):
    """down[y]=bitmask over all elements strictly below y"""
    d=len(levels)-2; f={}
    def go(S,cnt,last):
        f[S]=sum(cnt.values()) if S else 1
        for j in range(last+1,d+1):
            n={}
            for y in levels[j]:
                n[y]=1 if not S else sum(c for x,c in cnt.items() if down[y]>>x&1)
            go(S|{j},n,j)
    go(frozenset(),{},0); return f
def simplicial(h):
    d=len(h)-1
    F=[sum(comb(d-j,i-j)*h[j] for j in range(i+1)) for i in range(d+1)]
    f={}
    for S in subsets(d):
        t=1; T=sorted(S,reverse=True)
        if T:
            t=F[T[0]]
            for a,b in zip(T,T[1:]): t*=comb(a,b)
        f[S]=t
    return cd_from_flags(f,d)
rev=lambda c:{w[::-1]:x for w,x in c.items()}
@lru_cache(None)
def cyc(d,n): return rev(simplicial([comb(n-d-1+min(i,d-i),min(i,d-i)) for i in range(d+1)]))
@lru_cache(None)
def sta(d,n): return rev(simplicial([1]+[n-d]*(d-1)+[1]))
class RA:
    def __init__(s,com): s.com=set(map(frozenset,com)); s.nf=lru_cache(None)(s._nf); s.cov=lru_cache(None)(s._cov)
    def c(s,a,b): return frozenset((a,b)) in s.com
    def _nf(s,w):
        w=list(w); ch=True
        while ch:
            ch=False
            for i in range(len(w)):
                for j in range(i+1,len(w)):
                    if w[j]==w[i]: del w[j],w[i]; ch=True; break
                    if not s.c(w[i],w[j]): break
                if ch: break
        out=[]
        while w:
            best=min(i for i in range(len(w)) if all(s.c(w[i],w[j]) for j in range(i)) and
              w[i]==min(w[p] for p in range(len(w)) if all(s.c(w[p],w[j]) for j in range(p))))
            out.append(w.pop(best))
        return tuple(out)
    def _cov(s,x): return {y for i in range(len(x)) for y in [s.nf(x[:i]+x[i+1:])] if len(y)==len(x)-1}
    def len(s,x): return len(x)
class Sym:
    def cov(s,p):
        r=set()
        for i in range(len(p)):
            for j in range(i+1,len(p)):
                if p[i]>p[j] and not any(p[j]<p[m]<p[i] for m in range(i+1,j)):
                    q=list(p); q[i],q[j]=q[j],q[i]; r.add(tuple(q))
        return r
    def len(s,p): return sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def interval(G,u,v):
    k=G.len(u); lev=[{v}]
    for _ in range(G.len(v)-k): lev.append(set().union(*(G.cov(x) for x in lev[-1])))
    if u not in lev[-1]: return None
    lev=lev[::-1]; keep=[{u}]
    for L in lev[1:]: keep.append({x for x in L if G.cov(x)&keep[-1]})
    idx={}; down={}
    levels=[]
    for L in keep:
        lv=[]
        for x in sorted(L):
            i=idx[x]=len(idx); m=0
            for y in G.cov(x):
                if y in idx: m|=down[idx[y]]|1<<idx[y]
            down[i]=m; lv.append(i)
        levels.append(lv)
    return levels,down
def cdint(G,u,v):
    I=interval(G,u,v)
    if I is None: return None
    d=len(I[0])-2
    return cd_from_flags(flags_graded(*I),d),[len(L) for L in I[0]]
def leq(A,B): return all(A[w]<=B[w] for w in A)
