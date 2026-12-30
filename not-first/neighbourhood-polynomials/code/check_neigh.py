import itertools, random
from fractions import Fraction
import mpmath as mp
mp.mp.dps=60
def brute(adj):   # exact N from the definition
    F={0}
    for m in adj:
        s=m
        while s: F.add(s); s=(s-1)&m
    c=[0]*(max(bin(f).count('1') for f in F)+1)
    for f in F: c[bin(f).count('1')]+=1
    return c
def graph(n,E):
    a=[0]*n
    for u,v in E: a[u]|=1<<v; a[v]|=1<<u
    return a
def add(*ps):
    r=[0]*max(map(len,ps))
    for p in ps:
        for i,c in enumerate(p): r[i]+=c
    return r
def scal(a,p): return [a*c for c in p]
def ypow(m):  # (1+x)^m
    r=[1]
    for i in range(m): r.append(r[-1]*(m-i)//(i+1))
    return r
X=[0,1]
def star(d): return add(ypow(d),X)
def H(p): d=p+1; h=2*(p*p+p+1); return add([1],scal(h,X),scal(h,add(ypow(d),[-1,-d])))
def G(k): return add([1,3*k,3*k*k,k**3],scal(3*k,add(ypow(k*k),[-1])),scal(-3*k*k,add(ypow(k),[-1])),scal(k**3,X))
def tr(p):
    while p and p[-1]==0: p=p[:-1]
    return p
assert brute(graph(2,[(0,1)]))==[1,2]; assert brute(graph(3,[(0,1),(1,2)]))==[1,3,1]
for d in range(1,8): assert brute(graph(d+1,[(0,i+1) for i in range(d)]))==tr(star(d))
W=list(itertools.product(range(2),repeat=3))
assert brute(graph(14,[(2*i+w[i],6+j) for j,w in enumerate(W) for i in range(3)]))==tr(G(2))
assert brute(graph(14,[(i,7+(i+s)%7) for i in range(7) for s in (0,1,3)]))==tr(H(2))
W=list(itertools.product(range(3),repeat=3))
assert brute(graph(36,[(3*i+w[i],9+j) for j,w in enumerate(W) for i in range(3)]))==tr(G(3))
print("formulas agree with brute force")
ev=lambda p,x: mp.polyval(list(map(mp.mpf,p[::-1])),x)
fam=[[1,2],[1,3,1]]+[H(p) for p in (2,3,5,7,11,13)]+[G(k) for k in (3,4,6,8,10,12)]
random.seed(1)
def attempt(x0):
    e=[(ev(p,x0)-1)/x0 for p in fam]
    best=None
    for t in itertools.combinations(range(len(fam)),3):   # triangle containing 0
        a,b,c=(e[i] for i in t); cr=lambda u,v: mp.im(mp.conj(u)*v)
        w=[cr(b,c),cr(c,a),cr(a,b)]
        if all(q>0 for q in w) or all(q<0 for q in w): best=(t,[abs(q) for q in w]); break
    if not best: return None
    t,w=best; q=mp.mpf(10)**12/max(w); m=[max(1,int(mp.nint(z*q))) for z in w]
    P=add([1-sum(m)],*[scal(mi,fam[i]) for mi,i in zip(m,t)])      # Lemma 3, exact integers
    dP=[i*c for i,c in enumerate(P)][1:]
    z=x0
    for _ in range(50): z=z-ev(P,z)/ev(dP,z)
    return abs(z-x0),abs(ev(P,z))/sum(m)
ok=no=0; worst=0
while ok+no<60:
    x0=mp.mpc(random.uniform(-2,0),random.uniform(0.03,1))
    if abs(x0+1)>=0.97: continue
    r=attempt(x0)
    if r is None: no+=1; print("small family not enough at",mp.nstr(x0,4)); continue
    assert r[0]<1e-6 and r[1]<1e-30,(x0,r); ok+=1; worst=max(worst,r[0])
print(ok,"points: exact root within",mp.nstr(worst,3),"; not covered by this small family:",no)
