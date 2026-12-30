"""Exact check of D >= mu - floor(g/2) for 2-edge-connected simple plane graphs with mu > g.
Every 2-edge-connected plane graph arises from a cycle by adding ears (paths or closed ears) inside faces.
usage: check_plane.py exhaustive MAXEDGES | random COUNT SEED | sharp"""
import sys, random
from collections import deque
def start(n): return [[(i-1)%n,(i+1)%n] for i in range(n)], [list(range(n)),list(range(n))[::-1]]
def ear(adj,faces,fi,i,j,L):   # ear with L edges between corners i<=j of face fi; None if not simple
    f=faces[fi]; u,v=f[i],f[j]; n=len(adj)
    if u==v and L<3 or L==1 and v in adj[u]: return None
    if i!=j and u==v and L<3: return None
    a=[r[:] for r in adj]+[[] for _ in range(L-1)]
    p=[u]+list(range(n,n+L-1))+[v]
    for s,t in zip(p,p[1:]): a[s].append(t); a[t].append(s)
    f1=f[i:j+1]+p[1:-1][::-1]            # walk u..v along f, back along the ear
    f2=f[j:]+f[:i+1]+p[1:-1]             # v..u along f, forward along the ear
    if i==j: f1=[u]+p[1:-1][::-1]
    # drop duplicated closing vertices
    return a, faces[:fi]+faces[fi+1:]+[f1,f2]
def params(adj,faces):
    mu=min(map(len,faces)); g=10**9; D=0
    for s in range(len(adj)):
        d={s:0}; par={s:-1}; q=deque([s])
        while q:
            x=q.popleft()
            for y in adj[x]:
                if y not in d: d[y]=d[x]+1; par[y]=x; q.append(y)
                elif par[x]!=y: g=min(g,d[x]+d[y]+1)
        assert len(d)==len(adj); D=max(D,max(d.values()))
    return mu,g,D
def euler(adj,faces):
    m=sum(map(len,adj))//2; assert len(adj)-m+len(faces)==2 and sum(map(len,faces))==2*m
stat={}
def test(adj,faces):
    mu,g,D=params(adj,faces); assert mu>=g
    stat['all']=stat.get('all',0)+1
    if mu>g:
        s=D-(mu-g//2); assert s>=0,(adj,faces,mu,g,D)
        stat['mu>g']=stat.get('mu>g',0)+1; stat['slack %d'%s]=stat.get('slack %d'%s,0)+1
    assert 2*D>=2*mu-g-1                                    # Conj 7.4
    assert mu-g<=max(0,2*D-mu)                              # Conj 7.3 (least admissible k)
mode=sys.argv[1]
if mode=='exhaustive':
    M=int(sys.argv[2]); seen=set()
    def canon(adj,faces):   # canonical form of the plane graph from its face walks (both orientations)
        best=None
        for fs in (faces,[f[::-1] for f in faces]):
            nxt={}                                         # dart -> (next dart in face)
            for f in fs:
                k=len(f)
                for i in range(k): nxt[f[i],f[(i+1)%k]]=(f[(i+1)%k],f[(i+2)%k])
            for d0 in nxt:
                num={d0:0}; order=[d0]; code=[]
                for d in order:
                    for e in (nxt[d],(d[1],d[0])):
                        if e not in num: num[e]=len(order); order.append(e)
                        code.append(num[e])
                    if best is not None and code>best[:len(code)]: break
                else:
                    if best is None or code<best: best=code
        return tuple(best)
    todo=[start(n) for n in range(3,M+1)]
    while todo:
        adj,faces=todo.pop(); c=canon(adj,faces)
        if c in seen: continue
        seen.add(c); euler(adj,faces); test(adj,faces); m=sum(map(len,adj))//2
        for fi,f in enumerate(faces):
            for i in range(len(f)):
                for j in range(i,len(f)):
                    for L in range(1,M-m+1):
                        r=ear(adj,faces,fi,i,j,L)
                        if r: todo.append(r)
elif mode=='random':
    random.seed(int(sys.argv[3]))
    for _ in range(int(sys.argv[2])):
        adj,faces=start(random.randint(3,9)); B=random.randint(3,12)
        for _ in range(random.randint(1,7)):
            fi=max(range(len(faces)),key=lambda t:len(faces[t])+random.random()*6); k=len(faces[fi])
            i,j=sorted((random.randrange(k),random.randrange(k)))
            r=ear(adj,faces,fi,i,j,random.randint(max(1,B-3),B+1))
            if r: adj,faces=r
        euler(adj,faces); test(adj,faces)
else:
    for g in range(3,9):
        h=g//2
        for l in range(g+1,g+12,2) if g%2==0 else range(g,g+12,2):
            adj,faces=start(g); r=ear(adj,faces,0,0,h,l); 
            fi=next(i for i,f in enumerate(r[1]) if sorted(f)==list(range(g)))
            f=r[1][fi]; i,j=sorted((f.index(0),f.index(h))); r=ear(*r,fi,i,j,l); euler(*r)
            mu,gg,D=params(*r); assert gg==g and mu==l+h and D==mu-h,(g,l,mu,gg,D)
    print("sharp for g=3..8")
print(stat)
