# Theorem B: numerators by status patterns, compared with direct lattice counts; mixed odd/even path lengths.
import os,sys,random
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from check_edge import points,mul,right_roots,shifted
from itertools import product
from math import comb
from fractions import Fraction
def subl(n,E,L):
    N=n;F=[]
    for (a,b),l in zip(E,L):
        p=[a]+list(range(N,N+l-1))+[b];N+=l-1;F+=list(zip(p,p[1:]))
    return N,F
def cycles(n,E):
    # directed simple cycles as tuples of +-1/0 on edges (edge e = tail->head)
    out=set();m=len(E)
    def go(st,v,used,vec):
        for e,(a,b) in enumerate(E):
            if e in used: continue
            for s,x,y in ((1,a,b),(-1,b,a)):
                if x!=v: continue
                w=vec[:];w[e]=s
                if y==st: out.add(tuple(w))
                elif y not in go.vis:
                    go.vis.add(y);go(st,y,used|{e},w);go.vis.discard(y)
    for v in range(n): go.vis={v};go(v,v,frozenset(),[0]*m)
    return out
def P(d):
    r=[0]*(max(d)+1)
    for i,c in d.items(): r[i]+=c
    return r
def add(a,b):
    if len(a)<len(b):a,b=b,a
    a=a[:]
    for i,c in enumerate(b):a[i]+=c
    return a
def mono(i): return [0]*i+[1]
def one(i): return [1]+[0]*(i-1)+[-1] if i else [0]
def series_num(n,E,L,seed=1):
    # orient so that a_e is totally unimodular after switching the colour class: colour G' and use tail->head as given
    random.seed(seed);m=len(E);h=[random.randrange(1,10**6) for _ in E]
    # colours of the vertices of G in G'
    col={0:0};ch=True
    while ch:
        ch=False
        for (a,b),l in zip(E,L):
            for x,y in((a,b),(b,a)):
                if x in col and y not in col: col[y]=(col[x]+l)%2;ch=True
    assert all((col[a]+col[b]+l)%2==0 for (a,b),l in zip(E,L)),'not bipartite'
    # even path: w adds +1 at first vertex a, -1 at b ; odd: +1 at both.  After switching colour 1: orientation sign
    OR=[((a,b) if col[a]==0 else (b,a)) for (a,b) in E]
    neg=[c for c in cycles(n,OR) if sum(x*y for x,y in zip(c,h))<0]
    g=[]
    for l in L:
        o=(l+1)//2;ev=l//2      # odd and even places
        if l%2==0: g.append([mul(one(o),one(ev)),mul(mono(ev),one(o)),mul(mono(o),one(ev)),mono(o+ev)])
        else:      g.append([mul(one(o),one(ev)),mul(mono(ev),one(o)),mul(mono(o),one(ev)),mono(o+ev)])
    tot=[0]
    for st in product(range(4),repeat=m):   # 0: U=0 ; 1: w=0<U ; 2: w=U>0 ; 3: 0<w<U
        if any(all(not((x>0 and s in(0,2)) or (x<0 and s in(0,1))) for x,s in zip(c,st) if x) for c in neg): continue
        p=[1]
        for e,s in enumerate(st): p=mul(p,g[e][s])
        tot=add(tot,p)
    return tot
def hstar(n,E,L):
    p=series_num(n,E,L);D=n+sum(l-1 for l in L)-2
    for _ in range(sum(L)-D-1):          # divide by (1-q)
        q=[];c=0
        for x in p: c+=x;q.append(c)
        assert q[-1]==0;p=q[:-1]
    while p[-1]==0:p.pop()
    return p,D
if __name__=='__main__':
    K4=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
    for n,E,L,T in [(2,[(0,1)]*3,(3,3,3),4),(2,[(0,1)]*3,(2,4,4),4),(2,[(0,1)]*3,(3,5,1),4),(3,[(0,1),(0,1),(1,2),(0,2)],(3,3,1,2),4),(3,[(0,1),(0,1),(1,2),(1,2),(0,2)],(3,1,3,3,2),4),(4,K4,(1,2,1,1,2,1),4),(4,K4[:-1],(1,1,2,2,3),4)]:
        H,D=hstar(n,E,L);N,F=subl(n,E,L);assert D==N-2
        print(L,H,all(points(N,F,t)==sum(H[j]*comb(t+D-j,D) for j in range(min(t,len(H)-1)+1)) for t in range(T)),flush=True)
    k=12
    for E,L in [([(0,1)]*4,(28,28,30,28)),([(0,1)]*4,(29,29,31,29)),([(0,1)]*4,(32,32,28,28))]:
        H,D=hstar(2,E,L);print(L,'D',D,'roots with Re>D-1:',right_roots(shifted(H,D,D-1)),flush=True)
    L=(19,20,19,19,20,19);H,D=hstar(4,K4,L);print('K4',L,'D',D,'roots with Re>D-1:',right_roots(shifted(H,D,D-1)))
