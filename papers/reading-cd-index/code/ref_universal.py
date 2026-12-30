# exhaustive: all words v up to renaming in universal groups, all u of length k: args d k
from ref_lib import *
d,k=int(sys.argv[1]),int(sys.argv[2]); l=d+k+1; G=RA([])
def words(w,m):
    if len(w)==l: yield tuple(w); return
    for a in range(m+1):
        if not w or w[-1]!=a: yield from words(w+[a],max(m,a+1))
C=cyc(d,l);S=sta(d,l); N=viol=eq=0; ex=None; mx={w:0 for w in C}
for v in words([],0):
    if len(set(v))==l: continue
    L={v}
    for _ in range(d+1): L=set().union(*(G.cov(x) for x in L))
    for u in L:
        c,_=cdint(G,u,v); N+=1; assert leq(c,C),(u,v); eq+=c==C
        for w in c: mx[w]=max(mx[w],c[w])
        if not leq(c,S):
            viol+=1; ex=ex or (u,v)
    G.nf.cache_clear(); G.cov.cache_clear()
print('d',d,'k',k,'intervals',N,'violate Reading',viol,ex,'cyclic equality',eq,'max',mx,'stacked',S,flush=True)
