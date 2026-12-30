# explicit colourings. ring(k,m): k>=3 groups of m vertices (m even or m=1), each group complete and completely joined to the next group.
# t = k(2m-1) colours, n = km, degree 3m-1. For k = 3 this is the complete graph K_{3m} with 2n-3 colours.
import sys
def kap(m,x,y):               # 1-factorisation of K_m, colours 0..m-2
    q=m-1
    if x==q: x,y=y,x
    return (2*x)%q if y==q else (x+y)%q
def ring(k,m):
    T=2*m-1; E={}
    for i in range(k):
        for x in range(m):
            for y in range(x): E[(i,x),(i,y)]=i*T+m+kap(m,x,y)
            for y in range(m): E[(i,x),((i+1)%k,y)]=(i*T+2*m-1+(x+y)%m)%(k*T)
    return k*T,E
def bip(m,n):                 # K_{m,n}, m,n>=2, with m+n colours
    return m+n,{(('a',i),('b',j)):(m+n-1 if (i,j)==(m-1,0) else i+j) for i in range(m) for j in range(n)}
def verify(t,E):
    assert len({frozenset(e) for e in E})==len(E) and set(c%t for c in E.values())==set(range(t))
    at={}
    for (u,v),c in E.items(): at.setdefault(u,[]).append(c%t); at.setdefault(v,[]).append(c%t)
    for S in at.values():
        s=set(S); assert len(s)==len(S) and any(all((a+i)%t in s for i in range(len(S))) for a in s)
    return len(at),max(map(len,at.values())),min(map(len,at.values()))
if __name__=="__main__":
    for m in [1,2,4,6,8,10,16]:
        for k in range(3,9):
            t,E=ring(k,m); n,D,d=verify(t,E); assert n==k*m and D==d==3*m-1
            if k==3: assert len(E)==n*(n-1)//2 and t==2*n-3; print("K_%d: %d colours = 2n-3"%(n,t))
    for m in range(2,13):
        for n in range(2,13): t,E=bip(m,n); assert verify(t,E)[0]==m+n==t and len(E)==m*n
    print("ring(k,m) and K_{m,n} ok")
