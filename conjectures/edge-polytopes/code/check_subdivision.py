import sys,random
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from check_edge import points,mul,right_roots,shifted
from itertools import combinations
from math import comb
def forests(n,E):
    f=[0]*n
    for r in range(n):
        for S in combinations(E,r):
            p=list(range(n))
            def g(a):
                while p[a]!=a:a=p[a]
                return a
            ok=True
            for a,b in S:
                a,b=g(a),g(b)
                if a==b: ok=False;break
                p[a]=b
            f[r]+=ok
    return f
def hvec(n,E):
    f=forests(n,E);r=n-1;h=[0]*(r+1)       # sum f_i Q^i (1-Q)^(r-i)
    for i,c in enumerate(f):
        for j in range(r-i+1): h[i+j]+=c*(-1)**j*comb(r-i,j)
    return h
def sub(n,E,k):
    N=n;F=[]
    for a,b in E:
        p=[a]+list(range(N,N+2*k-1))+[b];N+=2*k-1;F+=list(zip(p,p[1:]))
    return N,F
def hs(n,E,k):
    h=hvec(n,E);H=[0]*(k*(n-1)+1)
    for i,c in enumerate(h):H[i*k]=c
    for _ in range(len(E)-n+1):H=mul(H,[1]*k)
    while H[-1]==0:H.pop()
    return H,h
if __name__=='__main__':
    K4=[(a,b) for a,b in combinations(range(4),2)]
    for name,n,E,k,T in [('K4',4,K4,1,4),('K4-e',4,K4[:-1],1,4),('K4-e',4,K4[:-1],2,3),('triangle+pendant',4,[(0,1),(1,2),(0,2),(2,3)],2,3),('fat triangle',3,[(0,1),(0,1),(1,2),(0,2)],2,4),('two digons',3,[(0,1),(0,1),(1,2),(1,2)],2,4),('fat path',3,[(0,1)]*3+[(1,2)],2,3)]:
        H,h=hs(n,E,k);N,F=sub(n,E,k);D=N-2
        got=[points(N,F,t) for t in range(T)];ex=[sum(H[j]*comb(t+D-j,D) for j in range(min(t,len(H)-1)+1)) for t in range(T)]
        print(name,k,h,got==ex,got,flush=True)
    for name,n,E,ks in [('K4',4,K4,(4,6,8,10,12)),('K4-e',4,K4[:-1],(4,6,8,10,12,14))]:
        for k in ks:
            H,h=hs(n,E,k);D=sub(n,E,k)[0]-2
            print(name,k,D,right_roots(shifted(H,D,0)),right_roots(shifted(H,D,D-1)),flush=True)
