# Checks for papers/rado-numbers, Section 3 (Python standard library only; run without arguments).
# 1. Theorem 3.1 (Conjecture 6.1): the lower-bound colouring for 2 <= q <= 25; the nineteen explicit
#    solutions of the upper bound for 4 <= q < 400; that they leave no 2-colouring for 4 <= q < 40.
# 2. Theorem 3.2: the colouring for the family b odd, a = 1 mod b.
# 3. Theorem 3.4: the colouring of [181] without a monochromatic solution of x+13y=78z.
# 4. For comparison: the colouring for the earlier family a = mb (continuable-intelligence repository).
# Solutions of x+ay=abz are enumerated through x=au, u+y=bz.
import itertools,sys
def sols(a,b,N):
    for u in range(1,N//a+1):
        for z in range(1,N+1):
            y=b*z-u
            if y>N: break
            if y>=1: yield a*u,y,z
def free(a,b,N,red):
    c=[None]+[bool(red(v)) for v in range(1,N+1)]
    return all(not(c[x]==c[y]==c[z]) for x,y,z in sols(a,b,N))
# 1. thm 6.1 lower colouring, solutions of upper bound, forced contradictions
for q in range(2,26):
    m=q//2; J=m-1 if q%2==0 else m
    N=q**3//2 if q%2==0 else (q**3+q)//2
    assert free(q,q,N-1,lambda v:(v%(q*q)==0) if v%q==0 else not(1<=v//q<=J and 1<=v%q<=J)),q
def contradiction(tr):
    ks=sorted({k for t in tr for k in t})
    return all(any(d[x]==d[y]==d[z] for x,y,z in tr) for c in itertools.product((0,1),repeat=len(ks)) for d in [dict(zip(ks,c))])
for q in range(4,400):
    m=q//2
    if q%2==0:
        N=q**3//2;B,D,E,F,G,H=q*m-1,q*m,q*m+m,m+1,q*q*(m-1),q*(q-1)*m
        tr=[(q,B,m),(D,E,F),(G,q,m),(G,H,B),(H,m,m),(H,E,q),(N,D,q),(N,q,F),(N,N,E)]
    else:
        N=(q**3+q)//2;P,S,T,F,G,K=q*(m+1),(q-1)*m-1,(q-1)*(m+1),m+1,q*q*(m-1),q*q*m
        tr=[(P,S,m),(P,T,F),(G,q,m),(K,K,T),(K,q,F),(K,P,q),(K,G,S),(N,m,F),(K,N,P),(N,T,q)]
    assert all(x+q*y==q*q*z and 1<=min(x,y,z) and max(x,y,z)<=N for x,y,z in tr),q
    if q<40: assert contradiction(tr)
print("6.1 ok")
# 2. family
for b in range(1,40,2):
    for a in range(b+1,6*b+2,b):
        r=b//2;N=a*b*(-(-b//4))-1
        assert free(a,b,N,lambda v:(1<=(v//a)%b<=r) if v%a==0 else not(1<=(-v)%b<=r)),(a,b)
print("family ok")
# 3. explicit colouring for (13,6)
def red(v):
    if v==6: return False
    if v==28: return True
    return (v//13)%6 in(1,2) if v%13==0 else v%6 in(0,1,2,3)
print("13,6 colouring", [N for N in range(160,190) if free(13,6,N,red)][-1])
# their colouring
for m in range(2,5):
    for b in range(m*m+m+1,m*m+m+8):
        a=m*b;N=a*a;T=N//a;v=(N+T)//b
        assert free(a,b,N,lambda n:n<b or(n>v and n%b) or n%(a*b)==0)
print("their family ok")
