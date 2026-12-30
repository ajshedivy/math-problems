# Independent check of Theorem 1.2(i) in the interval itself: elements of the right-angled group as
# trace-monoid normal forms (projections to non-commuting pairs), order from one-letter deletions.
import itertools, sys
from math import comb
def key(w,d):            # reduced words of a RACG agree iff projections to each non-commuting pair {a,b} and letter counts agree
    r=[]
    for a in range(d+1):
        for b in range(a+1,d+1):
            if (a,b)==(0,1): r.append((w.count(0),w.count(1)))
            else: r.append(tuple(x for x in w if x==a or x==b))
    return tuple(r)
def reduced(w,d):
    com=lambda a,b:{a,b}=={0,1}
    for i in range(len(w)):
        for j in range(i+1,len(w)):
            if w[j]==w[i]: return False
            if not com(w[i],w[j]): break
    return True
def contains(w,u):
    it=iter(w); return all(c in it for c in u)
out=[]
for d,ks in ((4,range(2,17)),(5,range(2,14)),(6,range(2,10)),(7,range(2,9)),(8,range(2,8)),(9,range(2,6))):
    for k in ks:
        l=k+d+1; v=[i%(d+1) for i in range(l)]; u=v[:k]; U=[u]
        for i in range(k-1):   # all reduced words of u: swap disjoint adjacent 01
            if {u[i],u[i+1]}=={0,1}: U+=[x[:i]+[x[i+1],x[i]]+x[i+2:] for x in U]
        f=[]
        for r in (1,2):
            S=set()
            for D in itertools.combinations(range(l),r):
                w=[x for i,x in enumerate(v) if i not in D]
                assert reduced(w,d)
                if any(contains(w,x) for x in U): S.add(key(w,d))
            f.append(len(S))
        exc=(f[1]-f[0])-(comb(l,2)-comb(k+1,2)-l)
        assert exc>=1 and f[0]<=l
        out.append((d,k,exc,exc==(k+d-1)//(d+1),f[0]==l))
for o in out: print(*o)
print('all match floor((k+d-1)/(d+1)):',all(o[3] for o in out), len(out),'cases')
