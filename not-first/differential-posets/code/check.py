"""Exact check of an 8-differential poset violating Miller-Reiner Conjectures 1.1 and 2.4 (arXiv:0811.1983).
Pure Python integers only. Ranks 0..3 are given explicitly; Wagner's extension adds higher ranks."""
from itertools import combinations
import random
r=8
star=lambda i:i^1                      # perfect matching M = {01,23,45,67} of K8
P1=list(range(8))
pairs=[frozenset(p) for p in combinations(range(8),2)]
P2=pairs+[(i,e) for i in range(8) for e in (0,1)]        # pairs cover i and j; (i,e) covers i only
low2={x:(set(x) if isinstance(x,frozenset) else {x[0]}) for x in P2}
def onefactors(V):                      # round-robin 1-factorisation of K6 on V
    a=V[5];c=V[:5];out=[]
    for s in range(5):
        out.append([frozenset((a,c[s]))]+[frozenset((c[(s+t)%5],c[(s-t)%5])) for t in (1,2)])
    return out
P3=[]                                   # each element of rank 3 = the set of rank 2 elements it covers
for i in range(8):
    V=[j for j in range(8) if j not in (i,star(i))]
    F=onefactors(V)
    extra=[(i,0),(i,1),frozenset((i,star(i)))]
    for s,f in enumerate(F):
        for e in f:
            c={frozenset((i,j)) for j in e}
            if s<3:c.add(extra[s])
            P3.append(frozenset(c))
    P3.append(frozenset(extra))
upd=lambda x:sum(x in c for c in P3)
singles=[]
for x in P2: singles+=[frozenset([x])]*(len(low2[x])+r-upd(x))
P3+=singles
def mat(rows,cols,cov): return [[int(cov(a,b)) for b in cols] for a in rows]
U0=[[1]*8]
U1=mat(P1,P2,lambda a,b:a in low2[b])
U2=mat(P2,P3,lambda a,b:a in b)
def mmt(A): return [[sum(x*y for x,y in zip(a,b)) for b in A] for a in A]
def mtm(A): return mmt([list(c) for c in zip(*A)])
def isdiff(Uprev,U):                    # U U^T - Uprev^T Uprev = r I   (DU - UD = rI)
    X=mmt(U);Y=mtm(Uprev)
    return all(X[i][j]-Y[i][j]==(r if i==j else 0) for i in range(len(X)) for j in range(len(X)))
def rank_mod(A,p):
    A=[[x%p for x in a] for a in A];rk=0
    for c in range(len(A[0])):
        q=next((i for i in range(rk,len(A)) if A[i][c]),None)
        if q is None: continue
        A[rk],A[q]=A[q],A[rk];iv=pow(A[rk][c],-1,p);A[rk]=[x*iv%p for x in A[rk]]
        for i in range(len(A)):
            if i!=rk and A[i][c]:
                f=A[i][c];A[i]=[(x-f*y)%p for x,y in zip(A[i],A[rk])]
        rk+=1
        if rk==len(A): break
    return rk
print('rank sizes',1,8,len(P2),len(P3))
print('rank 0: p1=r',len(P1)==r)
print('differential at rank 1,2:',isdiff(U0,U1),isdiff(U1,U2))
h=[int(isinstance(x,frozenset) and x not in [frozenset((i,star(i))) for i in range(8)]) for x in P2]
s=[sum(h[a]*U2[a][b] for a in range(len(P2))) for b in range(len(P3))]
print('sum of the 24 rows of H: entries',sorted(set(s)),' (all even => torsion in coker U_2)')
print('rank U_2: mod 2 =',rank_mod(U2,2),' mod 10007 =',rank_mod(U2,10007),' of',len(P2))
DU3=mtm(U2)
for i in range(len(P3)): DU3[i][i]+=r    # DU_3 = U_2 D_3 + r I
print('rank of DU_3 mod 2 =',rank_mod(DU3,2),'; a Smith form over Z[t] of DU_3+tI needs',len(P2))
# Wagner extension by two more ranks, checked
U3=[[0]*(len(P2)+r*len(P3)) for _ in P3]
for b in range(len(P3)):
    for a in range(len(P2)): U3[b][a]=U2[a][b]
    for e in range(r): U3[b][len(P2)+r*b+e]=1
random.seed(1)
def isdiff_sample(Uprev,U,n=4000):
    N=len(U);T=[list(c) for c in zip(*Uprev)];S=[(i,i) for i in range(N)]+[(random.randrange(N),random.randrange(N)) for _ in range(n)]
    return all(sum(x&y for x,y in zip(U[i],U[j]))-sum(x&y for x,y in zip(T[i],T[j]))==(r if i==j else 0) for i,j in S)
print('Wagner extension to rank 4 (diagonal + random pairs):',isdiff_sample(U2,U3))
if __import__('sys').argv[1:]==['dump']:
    idx={x:i for i,x in enumerate(P2)}
    print([sorted(idx[x] for x in c) for c in P3])
