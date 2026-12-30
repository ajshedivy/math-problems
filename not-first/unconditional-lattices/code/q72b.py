import itertools,sys
from collections import Counter
from check import Lat
# M: middle/atoms/coatoms as (kind, sign vector in {-1,0,1}^3)
def vec(sup): 
    return [tuple(dict(zip(sup,s)).get(i,0) for i in (1,2,3)) for s in itertools.product((1,-1),repeat=len(sup))]
ext=lambda u,v: all(a==0 or a==b for a,b in zip(u,v)) # v extends u
M=[('0',(0,0,0))]
M+=[('a',v) for v in vec((1,2))+vec((2,3))+vec((1,3))]
M+=[('m',v) for v in vec((1,))+vec((2,))+vec((3,))]
M+=[('b',v) for v in vec((1,3))+vec((2,3))+vec((1,2))]
S=lambda v: frozenset(i+1 for i in range(3) if v[i])
AT={1:(1,2),2:(2,3),3:(1,3)}; CO={1:(1,3),2:(1,2),3:(2,3)}
def base(f,g):
    k,u=f;l,v=g
    if k=='0': return l!='0'
    if k=='a' and l=='m': i=min(S(v)); return S(u)==set(AT[i]) and ext(v,u)
    if k=='m' and l=='b': i=min(S(u)); return S(v)==set(CO[i]) and ext(u,v)
    if k=='a' and l=='b': return any(base(f,h) and base(h,g) for h in M if h[0]=='m')
    return False
T={'0':lambda v:set(), 'a':lambda v:{(1,2):{2},(2,3):{3},(1,3):{1}}[tuple(sorted(S(v)))], 'b':lambda v:{1,2,3}, 'm':lambda v:{1:{1,2},2:{2,3},3:{3,1}}[min(S(v))]}
col=lambda f: frozenset(T[f[0]](f[1]))
# Z: join of colour classes. vertex of colour i<=3: (i,ei,e4), colour 4: (4,0,e4)
V={i:[(i,e,h) for e in (1,-1) for h in (1,-1)] for i in (1,2,3)}; V[4]=[(4,0,1),(4,0,-1)]
def simplices(cols):
    for r in range(len(cols)+1):
        for c in itertools.combinations(cols,r):
            for t in itertools.product(*(V[i] for i in c)): yield frozenset(t)
E=[(f,z) for f in M for z in simplices([c for c in (1,2,3,4) if c not in col(f)])]+['1']
idx={e:i for i,e in enumerate(E)}
def lt(i,j):
    x,y=E[i],E[j]
    if y=='1': return x!='1'
    if x=='1': return False
    return (x[0]==y[0] or base(x[0],y[0])) and x[1]<=y[1]
def act(i,e):
    if e=='1': return e
    (k,u),z=e
    if i<4: u=tuple(-a if j==i-1 else a for j,a in enumerate(u)); z=frozenset((c,-s if c==i else s,h) for c,s,h in z)
    else: z=frozenset((c,s,-h) for c,s,h in z)
    return ((k,u),z)
perms=[[idx[act(i,e)] for e in E] for i in (1,2,3,4)]
if __name__=='__main__':
    print('size',len(E)); L=Lat(len(E),lt,perms); L.check_order()
    print('lattice',L.check_lattice()); print('uncond',L.check_uncond())
    c=Counter(tuple(sorted(i+1 for i in L.supp(x))) for x in range(L.N))
    for r in range(5):
        for I in itertools.combinations((1,2,3,4),r): print(I,c.get(I,0),end='; ')
    print()
    for p in (2,3): print('CM mod',p,L.check_CM(p),flush=True)
