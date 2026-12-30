# standalone: python3 chkreg.py FILE N K  (breadth-first girth from every vertex)
import sys
from collections import deque
f,n,k=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]);A=[set() for _ in range(n)];m=0
for l in open(f):
    a,b=map(int,l.split());assert a!=b and 0<=a<n and 0<=b<n and b not in A[a];A[a].add(b);A[b].add(a);m+=1
assert all(len(x)==k for x in A),"not regular"
g=10**9
for s in range(n):
    D={s:0};P={s:-1};Q=deque([s])
    while Q:
        u=Q.popleft()
        for w in A[u]:
            if w not in D:D[w]=D[u]+1;P[w]=u;Q.append(w)
            elif P[u]!=w:g=min(g,D[u]+D[w]+1)
    assert len(D)==n
print("vertices",n,"edges",m,"degree",k,"girth",g)
assert g>=5
