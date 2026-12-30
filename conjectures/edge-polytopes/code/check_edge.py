"""S(m,k): two vertices joined by m disjoint paths with 2k edges each (subdivided K_{2,m}); D = m(2k-1).
Theta(m,k): two vertices joined by m disjoint paths with 2k-1 edges each (bipartite, planar); D = 2m(k-1).
Edge polytopes of connected graphs whose Ehrhart polynomial has a root with real part > D-1.  Integers/Fractions only.
Graph H(c,m): m disjoint odd cycles of length 2c+1 and a hub joined to one vertex of each; D = m(2c+1).
1. h*-formula against direct counts of lattice points.   2. exact Routh test: number of roots with Re > D-1."""
from fractions import Fraction as Fr
from math import comb,factorial
def hub(c,m):
    E=[];n=1
    for _ in range(m):
        v=list(range(n,n+2*c+1));n+=2*c+1
        E+=[(v[j],v[(j+1)%(2*c+1)]) for j in range(2*c+1)]+[(0,v[0])]
    return n,E
def points(n,E,t):
    """lattice points of t*P: integral x = sum y_e(e_u+e_v), y>=0, sum y = t; y can be taken half-integral"""
    S=set()
    def rec(i,rem,x):
        u,v=E[i]
        for k in (range(rem+1) if i<len(E)-1 else (rem,)):
            y=list(x);y[u]+=k;y[v]+=k
            if i<len(E)-1: rec(i+1,rem-k,y)
            elif all(a%2==0 for a in y): S.add(tuple(y))
    rec(0,2*t,[0]*n);return len(S)
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def hstar(c,m):
    pw=[[1]]
    for _ in range(m): pw.append(mul(pw[-1],[1]*(c+1)))
    h=[0]*(m*(2*c+1)+3)
    for j in range(m+1):
        for i,x in enumerate(pw[m-j]): h[i+(j*(2*c+1)+j%2)//2]+=comb(m,j)*x
    for i,x in enumerate(pw[m]): h[i+1]-=x
    while h[-1]==0: h.pop()
    return h
def theta(m,k):
    E=[];n=2
    for _ in range(m):
        p=[0]+list(range(n,n+2*k-2))+[1];n+=2*k-2;E+=list(zip(p,p[1:]))
    return n,E
def theta_hstar(m,k):
    """numerator 1 - sum_{j>=2} (-1)^j C(m,j) q^((k-1)j+1) [j-1]_q over (1-q)^((2k-1)m), reduced to (1-q)^(D+1)"""
    num=[0]*(k*m+2);num[0]=1
    for j in range(2,m+1):
        for i in range(j-1): num[(k-1)*j+1+i]-=(-1)**j*comb(m,j)
    for _ in range((2*k-1)*m-(2*m*(k-1)+1)):       # divide by (1-q)
        q=[];c=0
        for a in num: c+=a;q.append(c)
        assert c==0;num=q[:-1]
    while num[-1]==0: num.pop()
    return num
def sub(m,k):
    E=[];n=2
    for _ in range(m):
        p=[0]+list(range(n,n+2*k-1))+[1];n+=2*k-1;E+=list(zip(p,p[1:]))
    return n,E
def sub_hstar(m,k):
    h=[1]
    for _ in range(m-1): h=mul(h,[1]*k)
    return mul(h,[1]+[0]*(k-1)+[m-1])
def shifted(h,D,a):
    """coefficients (ascending) of D!*E(s+a)"""
    tot=[0]*(D+1)
    for j,w in enumerate(h):
        p=[1]
        for i in range(D): p=mul(p,[a+D-j-i,1])
        tot=[x+w*y for x,y in zip(tot,p)]
    return tot
def right_roots(p):
    """Routh: number of roots of p (ascending coefficients) with positive real part; asserts the regular case"""
    p=[Fr(x) for x in p[::-1]];r0=p[0::2];r1=p[1::2];col=[r0[0]];deg=len(p)-1
    for _ in range(deg):
        assert r1 and r1[0]!=0
        col.append(r1[0]);q=r0[0]/r1[0]
        r1e=r1+[Fr(0)]*(len(r0)-len(r1))
        r0,r1=r1,[r0[i+1]-q*r1e[i+1] for i in range(len(r0)-1)]
    return sum((a>0)!=(b>0) for a,b in zip(col,col[1:]))
if __name__=='__main__':
    for c,m,T in ((1,3,6),(2,2,6),(2,3,4)):
        n,E=hub(c,m);h=hstar(c,m);D=n-1
        for t in range(T): assert points(n,E,t)==sum(h[j]*comb(t+D-j,D) for j in range(min(t,len(h)-1)+1))
        print('H(%d,%d)'%(c,m),'h* =',h,'agrees with direct counts for t <',T)
    assert right_roots([-6,11,-6,1])==3 and right_roots([6,11,6,1])==0 and right_roots(mul([5,-2,1],[3,1]))==2
    for m,k,T in ((3,1,3),(3,2,5),(4,2,5),(3,3,4)):
        n,E=sub(m,k);h=sub_hstar(m,k);D=n-2
        for t in range(T): assert points(n,E,t)==sum(h[j]*comb(t+D-j,D) for j in range(min(t,len(h)-1)+1))
        print('S(%d,%d)'%(m,k),'h* =',h,'agrees with direct counts for t <',T)
    for m,k,a in ((5,3,0),(3,5,0),(4,14,107),(3,20,116)):
        D=m*(2*k-1);print('S(%d,%d): vertices %d, D = %d, roots with real part > %d: %d'%(m,k,D+2,D,a,right_roots(shifted(sub_hstar(m,k),D,a))),flush=True)
    for m,k,T in ((3,2,4),(4,2,4),(3,3,4)):
        n,E=theta(m,k);h=theta_hstar(m,k);D=n-2
        for t in range(T): assert points(n,E,t)==sum(h[j]*comb(t+D-j,D) for j in range(min(t,len(h)-1)+1))
        print('Theta(%d,%d)'%(m,k),'h* =',h,'agrees with direct counts for t <',T)
    for m,k,a in ((4,4,0),(3,6,0),(4,14,103),(3,20,113)):
        D=2*m*(k-1);print('Theta(%d,%d): vertices %d, D = %d, roots with real part > %d: %d'%(m,k,D+2,D,a,right_roots(shifted(theta_hstar(m,k),D,a))),flush=True)
    for c,m,a in ((1,5,0),(2,3,0),(12,4,99),(18,3,110),(10,5,104)):
        print('H(%d,%d): vertices %d, D = %d, roots with real part > %d: %d'%(c,m,m*(2*c+1)+1,m*(2*c+1),a,right_roots(shifted(hstar(c,m),m*(2*c+1),a))),flush=True)
