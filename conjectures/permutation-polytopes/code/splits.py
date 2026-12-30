# Independent check: order, dimension (2 ways), ALL splits by exhaustive search, exact face dimensions.
import sys, itertools as it
from fractions import Fraction as Fr
from collections import Counter
s,t=int(sys.argv[1]),int(sys.argv[2])
Xs=list(it.product((0,1),repeat=s)); Ys=list(it.product((0,1,2),repeat=t))
X=[(x,y) for x in Xs for y in Ys]; N=len(X)
pairs=[(i,j) for i in range(s) for j in range(t)]
# --- group on 6st points: generators as permutations, closure
def perm(x,y):
    p=[]
    for k,(i,j) in enumerate(pairs):
        for a in range(2):
            for b in range(3): p.append(6*k+3*((a+x[i])%2)+(b+y[j])%3)
    return tuple(p)
gens=[perm(tuple(int(k==i) for k in range(s)),(0,)*t) for i in range(s)]+[perm((0,)*s,tuple(int(k==j) for k in range(t))) for j in range(t)]
e=tuple(range(6*s*t)); G={e}; fr=[e]
while fr:
    nf=[]
    for g in fr:
        for h in gens:
            q=tuple(h[a] for a in g)
            if q not in G: G.add(q); nf.append(q)
    fr=nf
assert G=={perm(x,y) for x,y in X}
def rank(M):
    M=[[Fr(v) for v in r] for r in M]; r=0; n=len(M[0])
    for c in range(n):
        p=next((k for k in range(r,len(M)) if M[k][c]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for k in range(r+1,len(M)):
            if M[k][c]:
                f=M[k][c]/M[r][c]; M[k]=[a-f*b for a,b in zip(M[k],M[r])]
        r+=1
    return r
def gram_rank(vs):  # rank of integer vectors via Gram matrix, exact
    c=list(zip(*vs)); return rank([[sum(a*b for a,b in zip(u,v)) for v in c] for u in c])
# full permutation matrices: distinct entry-functions as columns
cols={}
for g in G:pass
GL=[perm(x,y) for x,y in X]
colset={tuple(int(g[a]==b) for g in GL) for a in range(6*s*t) for b in range(6*s*t)}
colset.discard((0,)*N)
dim_rank=rank([list(c) for c in colset])-1   # (1,..,1) is in the span: each row sums to 1
# characters: number of nontrivial constituents. chi (a,c) appears iff <perm char,chi> != 0
fix={k:sum(1 for a in range(6*s*t) if GL[k][a]==a) for k in range(N)}
def mult(a,c):
    r=[0,0,0]
    for k,(x,y) in enumerate(X):
        r[sum(p*q for p,q in zip(c,y))%3]+=fix[k]*(-1)**(sum(p*q for p,q in zip(a,x))%2)
    assert r[1]==r[2]; assert (r[0]-r[1])%N==0; return (r[0]-r[1])//N
con=[(a,c) for a in Xs for c in Ys if mult(a,c)]
print("order",len(G),"degree",6*s*t,"dim by rank",dim_rank,"dim by characters",len(con)-1,"2d",2*dim_rank)
# --- all functions f with every x-fibre and y-fibre depending on <=1 coordinate
opts=[0,(1<<len(Xs))-1]
for i in range(s):
    m=sum(1<<k for k,x in enumerate(Xs) if x[i]); opts+= [m,m^opts[1]]
allowed=set()
for j in range(t):
    for h in it.product((0,1),repeat=3): allowed.add(tuple(h[y[j]] for y in Ys))
pre=[{a[:k] for a in allowed} for k in range(len(Ys)+1)]
sol=[]
def dfs(k,ch,pats):
    if k==len(Ys): sol.append(pats); return
    for m in opts:
        np=[p+((m>>q)&1,) for q,p in enumerate(pats)]
        if all(p in pre[k+1] for p in set(np)): dfs(k+1,ch,np)
dfs(0,None,[()]*len(Xs))
F=[tuple(v for p in f for v in p) for f in sol]; F=[f for f in F if 0<sum(f)<N]
print("functions meeting fibre condition (nonconstant):",len(F))
# --- exact membership in affine functions V by ANOVA projection
idx={}
def avg(f,key):
    S={};C=Counter()
    for v,(x,y) in zip(f,X): k=key(x,y); S[k]=S.get(k,0)+v; C[k]+=1
    return [Fr(S[key(x,y)],C[key(x,y)]) for x,y in X]
def inV(f):
    tot=[Fr((s-1)*(t-1)*sum(f),N)]*N
    for i in range(s):
        a=avg(f,lambda x,y:x[i]); tot=[u-(t-1)*v for u,v in zip(tot,a)]
    for j in range(t):
        a=avg(f,lambda x,y:y[j]); tot=[u-(s-1)*v for u,v in zip(tot,a)]
    for i,j in pairs:
        a=avg(f,lambda x,y:(x[i],y[j])); tot=[u+v for u,v in zip(tot,a)]
    return all(u==v for u,v in zip(tot,f))
bad=[f for f in F if not inV(f)]
print("of these NOT affine (so not splits):",len(bad))
# basis of V
B=[[1]*N]+[[x[i] for x,y in X] for i in range(s)]+[[int(y[j]==b) for x,y in X] for j in range(t) for b in (1,2)]+[[x[i]*int(y[j]==b) for x,y in X] for i,j in pairs for b in (1,2)]
R=list(zip(*B))
tab=Counter(); cx=Counter()
dimP=gram_rank(R)-1; assert dimP==dim_rank
xs={tuple(int(x[i]==a) for x,y in X) for i in range(s) for a in (0,1)}
ys={tuple(int(y[j]==b) for x,y in X) for j in range(t) for b in (0,1,2)}
for f in F:
    c=dimP-(gram_rank([r for r,v in zip(R,f) if v])-1)
    k=(str(Fr(sum(f),N)),c); tab[k]+=1
    if f in xs: cx[k,'x_i=a']+=1
    if f in ys: cx[k,'y_j=b']+=1
print("(density, codim): count"); [print("  ",k,v) for k,v in sorted(tab.items())]
print("canonical:",dict(cx))
open(f"splits_{s}_{t}.txt","w").write("\n".join("".join(map(str,f)) for f in F))
