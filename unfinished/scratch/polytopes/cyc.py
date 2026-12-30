# compare |Aff| vs |Comb| for real representation polytopes of abelian groups
import itertools,sys,math,numpy as np
from pynauty import Graph,autgrp
def rays(V,n):
    # V: n x k basis matrix (functions on G), cone {x: Vx>=0}; double description, float
    k=V.shape[1]
    # pick k independent rows
    idx=[];M=np.zeros((0,k))
    for i in range(n):
        N=np.vstack([M,V[i]])
        if np.linalg.matrix_rank(N,tol=1e-8)>len(idx): M=N;idx.append(i)
        if len(idx)==k:break
    R=np.linalg.inv(M).T
    R=[r/np.linalg.norm(r) for r in R]
    done=list(idx)
    rest=[i for i in range(n) if i not in idx]
    for i in rest:
        vals=[float(V[i]@r) for r in R]
        P=[j for j in range(len(R)) if vals[j]>1e-9];Z=[j for j in range(len(R)) if abs(vals[j])<=1e-9];N=[j for j in range(len(R)) if vals[j]<-1e-9]
        A=np.array(R)@V[done].T
        T=[sum(1<<t for t in range(len(done)) if abs(a[t])<1e-9) for a in A]
        new=[]
        for p in P:
            for q in N:
                c=T[p]&T[q]
                if bin(c).count('1')<k-2: continue
                if any((T[s]&c)==c for s in range(len(R)) if s!=p and s!=q): continue
                r=vals[p]*R[q]-vals[q]*R[p]; new.append(r/np.linalg.norm(r))
        R=[R[j] for j in P+Z]+new
        done.append(i)
        if len(R)>6000: return None
    A=np.array(R)@V.T
    return [frozenset(t for t in range(n) if abs(a[t])<1e-8) for a in A]
def comb(n,F):
    adj={i:[] for i in range(n)}
    for j,f in enumerate(F): adj[n+j]=list(f)
    g=Graph(n+len(F),adjacency_dict=adj,vertex_coloring=[set(range(n)),set(range(n,n+len(F)))])
    a=autgrp(g); return round(a[1]*10**a[2])
def aff(n,K):
    vals=sorted(set(np.round(K,6).ravel())); 
    ind={v:i for i,v in enumerate(vals)}; L=max(1,math.ceil(math.log2(len(vals)+1)))
    adj={i:[] for i in range(n*L)}
    for l in range(L-1):
        for v in range(n): adj[l*n+v].append((l+1)*n+v)
    for a in range(n):
        for b in range(a):
            c=ind[round(float(K[a,b]),6)] if round(float(K[a,b]),6) in ind else min(range(len(vals)),key=lambda t:abs(vals[t]-K[a,b]))
            for l in range(L):
                if (c+1)>>l&1: adj[l*n+a].append(l*n+b)
    g=Graph(n*L,adjacency_dict=adj,vertex_coloring=[set(range(l*n,l*n+n)) for l in range(L)])
    a=autgrp(g); return round(a[1]*10**a[2])
def run(orders,maxchars=99):
    els=list(itertools.product(*[range(o) for o in orders])); n=len(els)
    ch=[]
    for c in els:
        m=tuple((-x)%o for x,o in zip(c,orders))
        if c<=m and any(c): ch.append((c,m))
    fun=[]
    for c,m in ch:
        th=[2*math.pi*sum(a*b/o for a,b,o in zip(c,e,orders)) for e in els]
        if c==m: fun.append(np.array([[round(math.cos(t))] for t in th],float))
        else: fun.append(np.array([[math.sqrt(2)*math.cos(t),math.sqrt(2)*math.sin(t)] for t in th]))
    seen=set();cnt=0;bad=0
    for r in range(1,len(ch)+1):
        for S in itertools.combinations(range(len(ch)),r):
            # faithful?
            V=np.hstack([np.ones((n,1))]+[fun[i] for i in S]); K=V@V.T
            if any(abs(K[0,j]-K[0,0])<1e-7 for j in range(1,n)): continue
            if len(orders)==1:
                key=min(tuple(sorted(min(u*ch[i][0][0]%n,-u*ch[i][0][0]%n) for i in S)) for u in range(1,n) if math.gcd(u,n)==1)
            else:
                key=tuple(sorted(tuple(np.sort(np.round(K[0],5)))+(0,)+tuple(sorted(tuple(sorted(np.round(K[i],4)*1000+np.round(K[0],4))) for i in range(n)))[0]))
                key=tuple(sorted(map(tuple,np.round(np.sort(np.column_stack([K[0]]),axis=0),4))))
                key=(aff(n,K),key)
            if key in seen: continue
            seen.add(key)
            F=rays(V,n)
            if F is None: print('skip',orders,S); continue
            a,c=aff(n,K),comb(n,F); cnt+=1
            if a!=c: bad+=1; print('DIFF',orders,[ch[i][0] for i in S],'dim',V.shape[1]-1,'facets',len(F),'aff',a,'comb',c,flush=True)
    print(orders,'tested',cnt,'diff',bad,flush=True)
if __name__=='__main__':
    for s in sys.argv[1:]: run([int(x) for x in s.split('x')])
