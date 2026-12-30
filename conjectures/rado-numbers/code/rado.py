import sys
from pysat.solvers import Cadical153
from math import gcd
def tri(eq,N):
    a,b,c=eq  # a x + b y = c z
    S=set()
    for z in range(1,N+1):
        for x in range(1,N+1):
            r=c*z-a*x
            if r<=0:
                if b>0: break
            if b<0:
                if r<0 and r%(-b)==0 and r//b<=N: S.add((x,r//b,z))
            elif r%b==0 and r//b<=N: S.add((x,r//b,z))
    return S
def rado(eq,lim):
    # incremental
    T=sorted((max(t),tuple(sorted(set(t)))) for t in tri(eq,lim))
    s=Cadical153(); s.add_clause([1]); i=0
    for N in range(1,lim+1):
        ch=False
        while i<len(T) and T[i][0]<=N:
            c=T[i][1]; s.add_clause(list(c)); s.add_clause([-v for v in c]); i+=1; ch=True
        if ch and not s.solve(): return N
    return None
if __name__=="__main__":
    print("3.4 a(x-y)=bz, conj b^2+b+1 (a<=b)")
    for b in range(1,8):
        print(b,b*b+b+1,[(a,rado((a,-a,b),b*b+b+3)) for a in range(1,b+1) if gcd(a,b)==1])
    print("3.7 x+ay=abz conj a^2")
    for b in range(1,6):
        print(b,[(a,a*a,rado((1,a,a*b),a*a+3)) for a in range(max(2,2*b-1),2*b+7)])
    print("6.1 x+qy=q^2z");
    for q in range(2,9): print(q,(q**3)/2 if q%2==0 else (q**3+q)/2, rado((1,q,q*q),q**3))
    print("6.2 (a+1)x+ay=2aw")
    for a in range(2,14): print(a,a*a,rado((a+1,a,2*a),a*a+3))
