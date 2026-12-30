"""Numerical test of the proof, made by the session that read the paper last.  Needs mpmath.
1. Counts the faces of G_k, H_p, K_{1,d} from the graphs and compares with the closed formulas for e_G.
2. At random points x0 it takes the graphs that the proof takes (three stars with u_d within 1/4 of the cube roots of
   unity; or K_2, P_3 and the first H_p, G_k within mu/2 of their limits), solves for the weights, rounds
   them to integers and counts the roots of N_G in the disc |x-x0| < 1/1000 by the argument principle.
   The winding number is computed in floating point from 720 points, so this is a test and not a proof."""
import itertools, random
import mpmath as mp
mp.mp.dps=400
def coeffs(n,E):
    nb=[0]*n
    for a,b in E: nb[a]|=1<<b; nb[b]|=1<<a
    seen={0}
    for m in set(nb):
        s=m
        while s: seen.add(s); s=(s-1)&m
    c=[0]*(n+1)
    for f in seen: c[bin(f).count('1')]+=1
    return c
def G(k):
    W=list(itertools.product(range(k),repeat=3))
    return 3*k+k**3,[(k*i+w[i],3*k+j) for j,w in enumerate(W) for i in range(3)]
def H(p):
    P=[v for v in itertools.product(range(p),repeat=3) if any(v) and next(x for x in v if x)==1]
    return 2*len(P),[(i,len(P)+j) for i,u in enumerate(P) for j,v in enumerate(P) if sum(a*b for a,b in zip(u,v))%p==0]
def fG(k,x): y=1+x; return ((1+k*x)**3-1+3*k*(y**(k*k)-1)-3*k*k*(y**k-1)+k**3*x)/x
def fH(p,x): y=1+x; d=p+1; h=2*(p*p+p+1); return h*(1-d+(y**d-1)/x)
def fS(d,x): return ((1+x)**d-1)/x+1
def formulas():
    pts=[mp.mpc(random.uniform(-2,1),random.uniform(-1.5,1.5)) for _ in range(4)]
    def same(g,f):
        c=coeffs(*g)
        for x in pts: assert abs(sum(a*x**i for i,a in enumerate(c))-1-x*f(x))<mp.mpf(10)**-300
    for k in (1,2,3,4): same(G(k),lambda x:fG(k,x))
    for p in (2,3,5): same(H(p),lambda x:fH(p,x))
    for d in range(1,10): same((d+1,[(0,i+1) for i in range(d)]),lambda x:fS(d,x))
    print('formulas agree with the definition')
def primes():
    return (p for p in itertools.count(2) if all(p%q for q in range(2,int(p**.5)+1)))
def test(x0,eps=mp.mpf('1e-3')):
    y=1+x0
    if abs(y)<1:
        lim=[mp.mpc(2),3+x0,mp.mpc(-1),1+x0**2]
        mu=min(max((mp.conj(mp.expjpi(2*mp.mpf(j)/720))*v).real for v in lim) for j in range(720)); assert mu>0
        p=next(p for p in primes() if abs(fH(p,x0)/(2*(p*p+p+1)*(p+1))+1)<mu/2)
        k=next(k for k in itertools.count(1) if abs(fG(k,x0)/k**3-(1+x0**2))<mu/2)
        F=[lambda x:mp.mpc(2),lambda x:3+x,lambda x:fH(p,x),lambda x:fG(k,x)]; info='p=%d k=%d'%(p,k)
    else:
        D=next(d for d in itertools.count(1) if abs(x0-1)/abs(y)**d<=.125)
        u=lambda d:abs(x0)/x0*(y/abs(y))**d
        ds=[next(d for d in itertools.count(D) if abs(u(d)-mp.expjpi(mp.mpf(2*j)/3))<.25) for j in range(3)]
        F=[(lambda d:lambda x:fS(d,x))(d) for d in ds]; info='d='+','.join(map(str,ds))
    v=[f(x0) for f in F]; cr=lambda a,b:(mp.conj(a)*b).imag
    for t in itertools.combinations(range(len(v)),3):
        a,b,c=(v[i] for i in t); w=[cr(b,c),cr(c,a),cr(a,b)]
        if all(x>0 for x in w) or all(x<0 for x in w): break
    else: raise AssertionError('no positive relation')
    w=[abs(x) for x in w]; M=max(w)
    for e in range(4,300,8):
        m=[max(1,int(mp.ceil(mp.mpf(10)**e*x/M))) for x in w]
        N=lambda x:1+x*sum(a*F[i](x) for a,i in zip(m,t))
        val=[N(x0+eps*mp.expjpi(2*mp.mpf(j)/720)) for j in range(720)]
        st=[mp.arg(val[(j+1)%720]/val[j]) for j in range(720)]
        if max(map(abs,st))<1.5 and int(mp.nint(sum(st)/(2*mp.pi)))>=1: return info
    raise AssertionError('no root found')
if __name__=='__main__':
    random.seed(20261230); formulas(); n=[0,0]
    while min(n)<20:
        x=mp.mpc(random.uniform(-2.3,1.2),random.uniform(.05,1.6)); i=int(abs(1+x)>1)
        if abs(abs(1+x)-1)<.02 or n[i]==20: continue
        s=test(x); n[i]+=1
        print('%.4f+%.4fi'%(x.real,x.imag),s,flush=True)
    print('a root within 1/1000 at all',n[0],'points inside and',n[1],'points outside')
