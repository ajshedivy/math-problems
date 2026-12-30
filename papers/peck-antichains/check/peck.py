# Independent check of the examples, from the definitions. usage: peck.py
import itertools as it
from math import comb
def osum(P,Q):
    n,R=P;m,S=Q
    return n+m,R|{(a+n,b+n) for a,b in S}|{(a,b+n) for a in range(n) for b in range(m)}
chain=lambda r:(r,{(a,b) for a in range(r) for b in range(a+1,r)})
def B(n): return 2**n,{(a,b) for a in range(2**n) for b in range(2**n) if a!=b and a&b==a}
def poly(P):
    n,R=P; bad=[0]*n
    for a,b in R: bad[a]|=1<<b; bad[b]|=1<<a
    c={}
    def go(i,forb,k):
        c[k]=c.get(k,0)+1
        for j in range(i,n):
            if not forb>>j&1: go(j+1,forb|bad[j],k+1)
    go(0,0,0); return [c[k] for k in sorted(c)]
def heights(P):
    n,R=P; dn=[[a for a,b in R if b==v] for v in range(n)]
    h={}
    def f(v):
        if v not in h:h[v]=max((f(a)+1 for a in dn[v]),default=0)
        return h[v]
    return [f(v) for v in range(n)]
def peck_brute(P):
    n,R=P;h=heights(P);W=[h.count(i) for i in range(max(h)+1)]
    assert W==W[::-1] and all(W[i]<=W[i+1] for i in range((len(W)-1)//2))
    o=sorted(range(n),key=lambda v:h[v]); dn=[[a for a,b in R if b==v] for v in range(n)]
    best=[0]*(len(W)+1)
    for X in range(2**n):
        L={};m=0
        for v in o:
            if X>>v&1: L[v]=1+max((L[a] for a in dn[v] if X>>a&1),default=0); m=max(m,L[v])
        best[m]=max(best[m],bin(X).count('1'))
    s=sorted(W,reverse=True); return all(max(best[:k+1])==sum(s[:k]) for k in range(1,len(W)+1)),W
P=lambda r,s:osum(osum(chain(r),(s,set())),chain(r))
T=lambda Q,t:osum(osum(chain(t),Q),chain(t))
def flags(c): return [i for i in range(1,len(c)-1) if c[i]**2<c[i-1]*c[i+1]],any(max(c[:i])>c[i]<max(c[i+1:]) for i in range(1,len(c)-1))
print(P(3,4)[0],poly(P(3,4)),flags(poly(P(3,4))),peck_brute(P(3,4)))
print(P(5,6)[0],poly(P(5,6)),flags(poly(P(5,6))),peck_brute(P(5,6)))
f=[];u=[]
for r in range(1,12):
    for s in range(1,17-2*r+1):
        c=poly(P(r,s)); assert c==([1,s+2*r]+[comb(s,i) for i in range(2,s+1)])
        if flags(c)[0]:f.append((s+2*r,r,s))
        if flags(c)[1]:u.append((s+2*r,r,s))
print(sorted(f)[:4],sorted(u)[:4])
for n,t in((3,16),(3,17),(4,15),(4,16),(4,19),(4,20)):
    c=poly(T(B(n),t)); print(n,t,2**n+2*t,c,flags(c))
def dist(P):
    n,R=P; le=[[a==b or (a,b) in R for b in range(n)] for a in range(n)]
    def ext(S,g): x=[c for c in S if all(g(c,e) for e in S)]; assert len(x)==1; return x[0]
    J=[[ext([c for c in range(n) if le[a][c] and le[b][c]],lambda x,y:le[x][y]) for b in range(n)] for a in range(n)]
    M=[[ext([c for c in range(n) if le[c][a] and le[c][b]],lambda x,y:le[y][x]) for b in range(n)] for a in range(n)]
    return all(M[a][J[b][c]]==J[M[a][b]][M[a][c]] for a in range(n) for b in range(n) for c in range(n))
print('distributive:',dist(T(B(3),17)),dist(T(B(4),20)))
