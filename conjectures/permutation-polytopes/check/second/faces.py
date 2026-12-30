# Exhaustive: all faces (containing e) up to dimension DMAX of P(G) for the listed groups. Own code; no use of the other session's scripts.
import sys, ast, numpy as np, networkx as nx, pickle
from collections import Counter, defaultdict
from scipy.spatial import ConvexHull
from networkx.algorithms.isomorphism import GraphMatcher
DMAX=6; part,parts=int(sys.argv[1]),int(sys.argv[2])
def bits(m):
    while m: b=m&-m; yield b.bit_length()-1; m^=b
def irank(M):
    M=[list(map(int,r)) for r in M]; r=0
    if not M: return 0
    for c in range(len(M[0])):
        p=next((k for k in range(r,len(M)) if M[k][c]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for k in range(r+1,len(M)):
            if M[k][c]: a,b=M[r][c],M[k][c]; M[k]=[a*y-b*x for x,y in zip(M[r],M[k])]
        r+=1
    return r
def hull(els,n):
    A=np.array([[int(g[i]==j+1) for i in range(n) for j in range(n)] for g in els]); A=A-A[0]
    cols=[]; r=0
    for c in range(A.shape[1]):
        if irank(A[:,cols+[c]].tolist())>r: cols.append(c); r+=1
    P=A[:,cols].astype(float)
    if r<2: return r,None
    if len(els)==r+1: full=(1<<len(els))-1; return r,[full^(1<<k) for k in range(len(els))]
    H=ConvexHull(P); F=set()
    for q in H.equations:
        v=P@q[:-1]+q[-1]; on=np.abs(v)<1e-7; assert (v[~on]<-1e-5).all()
        F.add(sum(1<<int(k) for k in np.nonzero(on)[0]))
    for f in list(F)[:200]:
        assert irank((A[list(bits(f))]-A[next(bits(f))])[:,cols].tolist())==r-1
    return r,list(F)
def faces_e(F,N,d):
    Fe=[f for f in F if f&1]; full=(1<<N)-1
    def clo(m):
        r=full
        for f in Fe:
            if m&~f==0: r&=f
        return r
    lev=[{1}]
    for k in range(min(d,DMAX)):
        nxt=set()
        for a in lev[-1]:
            cand=[]; seen=0
            rest=full&~a
            for v in bits(rest): cand.append(clo(a|1<<v))
            cs=set(cand)
            nxt|={c for c in cs if not any(o!=c and o&~c==0 for o in cs)}
        lev.append(nxt)
        if len(nxt)>60000: break
    return lev
def facets_in(W,F):   # facets of face W: maximal proper intersections
    I={W&f for f in F}-{W,0}; I=sorted(I,key=lambda x:-x.bit_count()); M=[]
    for a in I:
        if not any(a&~b==0 for b in M): M.append(a)
    return M
def edges_of(vs,FW):
    E=set()
    for i,u in enumerate(vs):
        for v in vs[i+1:]:
            r=-1; m=1<<u|1<<v
            for f in FW:
                if m&~f==0: r&=f
            if r==m: E.add((u,v)); E.add((v,u))
    return E
def isface(S,W,FW):
    if S==0: return True
    r=W
    for f in FW:
        if S&~f==0: r&=f
    return r==S
def inc(vs,FW):
    G=nx.Graph(); [G.add_node(('v',v),t=0) for v in vs]
    for f in FW:
        G.add_node(('f',f),t=1); [G.add_edge(('f',f),('v',v)) for v in bits(f)]
    return G
types=defaultdict(list)
def typ(W,FW):
    vs=list(bits(W)); G=inc(vs,FW); key=(len(vs),len(FW),nx.weisfeiler_lehman_graph_hash(G,node_attr='t',iterations=3))
    for k,H in enumerate(types[key]):
        if GraphMatcher(G,H,node_match=lambda a,b:a['t']==b['t']).is_isomorphic(): return key+(k,)
    types[key].append(G); return key+(len(types[key])-1,)
four=Counter(); wed=Counter(); bad=[]; ng=0; skipped=[]; trunc=0; cs=set()
lines=open("groups.txt").read().split("\n")[:-1]
for ln,l in enumerate(lines):
    if ln%parts!=part: continue
    n,o,e=l.split(" ",2); n=int(n); els=ast.literal_eval(e); els.sort()
    idx=els.index(list(range(1,n+1))); els[0],els[idx]=els[idx],els[0]
    A0=irank([[int(g[i]==j+1)-int(i==j) for i in range(n) for j in range(n)] for g in els])
    if A0>9 and len(els)!=A0+1: skipped.append((n,int(o),A0)); continue
    d,F=hull(els,n)
    if F is None: continue
    if len(els)==d+1: ng+=1; continue     # simplex: every face is a simplex
    lev=faces_e(F,len(els),d); ng+=1
    if len(lev)<=min(d,DMAX): trunc+=1
    for k,L in enumerate(lev):
        if k<2: continue
        for W in L:
            FW=facets_in(W,F)
            if len(FW)==k+1: continue      # simplex; handled by hand (wedge of simplex over simplex face: complement is a face)
            if k==4: four[typ(W,FW)]+=1
            vs=list(bits(W)); E=None
            for a in range(len(FW)):
                for b in range(a+1,len(FW)):
                    B,T=FW[a],FW[b]
                    if (B|T)!=W or B&T==0 or (B&~T).bit_count()!=(T&~B).bit_count(): continue
                    if E is None: E=edges_of(vs,FW)
                    phi={}; ok=True
                    for u in bits(B&~T):
                        nb=[v for v in bits(T&~B) if (u,v) in E]
                        if len(nb)!=1: ok=False; break
                        phi[u]=nb[0]
                    if not ok or len(set(phi.values()))!=len(phi): continue
                    Fp=B&T; FB=facets_in(B,FW) if k>1 else []
                    want={B,T}|{x|sum(1<<phi[u] for u in bits(x&~T)) for x in FB if x!=Fp}
                    if want!=set(FW): continue
                    comp=B&~T; good=isface(comp,B,FB); wed[(k,good)]+=1
                    if not good: bad.append((ln,W,B,T))
pickle.dump((dict(four),{k:v for k,v in types.items()},dict(wed),bad,ng,skipped,trunc),open(f"res{part}.pkl","wb"))
print(part,"groups",ng,"skipped",len(skipped),"truncated",trunc,"4-types",len(four),"wedges (dim,complement is face)",dict(wed),"violations",len(bad))
