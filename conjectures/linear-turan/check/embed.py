# Generic subhypergraph search written from the definitions only (not from the other session's code).
from itertools import combinations
def linear(E): return all(len(a&b)<=1 for a,b in combinations(E,2))
def contains(E,F):
    """is there an injective map of points taking every edge of F onto an edge of E? returns the images or None"""
    order=[0];rest=set(range(1,len(F)))
    while rest:
        k=next(i for i in sorted(rest) if any(F[i]&F[j] for j in order)); order.append(k);rest.remove(k)
    # for linear systems it suffices to match the full intersection pattern: which points coincide
    pts=list(set().union(*F)); inc={x:frozenset(i for i in range(len(F)) if x in F[i]) for x in pts}
    def good(im):
        n=len(im)
        for i in range(n-1):
            a,b=order[i],order[n-1]
            meet=im[i]&im[-1]
            want=bool(F[a]&F[b])
            if bool(meet)!=want: return False
        # concurrency pattern: distinct shared points of F -> distinct points of E
        loc={}
        for i in range(n):
            for j in range(i):
                x=next(iter(F[order[i]]&F[order[j]]),None)
                if x is None: continue
                y=next(iter(im[i]&im[j]))
                if loc.setdefault(x,y)!=y: return False
        return len(set(loc.values()))==len(loc)
    def rec(im):
        if len(im)==len(F): return im
        for e in E:
            if e in im: continue
            if good(im+[e]):
                r=rec(im+[e])
                if r: return r
    return rec([])
def path(k,r): return [frozenset(range(i*(r-1),i*(r-1)+r)) for i in range(k)]
def tri(r): return [frozenset([0,1]+[('a',i) for i in range(r-2)]),frozenset([1,2]+[('b',i) for i in range(r-2)]),frozenset([0,2]+[('c',i) for i in range(r-2)])]
def pend(k,at,r=3): return path(k,r)+[frozenset([at]+[('p',i) for i in range(r-1)])]
