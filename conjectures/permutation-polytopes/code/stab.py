# For one candidate group L=Lx x Ly: every usable stabiliser H, dimension reachable, forced orbits.
import sys, ast
from fractions import Fraction as Fr
from collections import Counter
rd=lambda f:[[v-1 for v in g] for g in ast.literal_eval(open(f).read())]
gx,gy=rd(sys.argv[1]),rd("LY1.txt")
gens=[tuple(9*g[a]+b for a in range(32) for b in range(9)) for g in gx]+[tuple(9*a+g[b] for a in range(32) for b in range(9)) for g in gy]
e=tuple(range(288)); G={e}; fr=[e]
while fr:
    n=[]
    for g in fr:
        for h in gens:
            q=tuple(h[a] for a in g)
            if q not in G: G.add(q); n.append(q)
    fr=n
assert len(G)==288; el={g[0]:g for g in G}; assert len(el)==288
print("abelian",all(tuple(b[x] for x in a)==tuple(a[x] for x in b) for a in gens for b in gens), "element orders",end=" ")
def order(g):
    k=1;h=g
    while h!=e: h=tuple(g[a] for a in h); k+=1
    return k
print(sorted(Counter(map(order,G)).items()))
spl={frozenset(k for k in range(288) if l[k]=='1') for l in open("splits_5_2.txt").read().split()}
use=[]
for S in spl:
    if 0 in S and len(S) in (48,96,144) and all(el[b][a] in S for a in S for b in S):
        cos={frozenset(g[a] for a in S) for g in G}          # {g : a^g=b} = right cosets Hc
        if len(cos)==288//len(S) and all(c in spl for c in cos): use.append(cos)
def rk(cosl):
    M=[[Fr(1 if k in c else 0) for k in range(288)] for cs in cosl for c in cs]; r=0
    M=[[sum(a*b for a,b in zip(u,v)) for v in M] for u in M]
    for c in range(len(M)):
        p=next((k for k in range(r,len(M)) if M[k][c]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for k in range(r+1,len(M)):
            if M[k][c]:
                f=M[k][c]/M[r][c]; M[k]=[a-f*b for a,b in zip(M[k],M[r])]
        r+=1
    return r
tot=rk(use)-1
print("usable stabilisers by index",Counter(map(len,use)),"largest reachable dim",tot)
if tot==29:
    forced=[u for u in use if rk([v for v in use if v is not u])-1<29]
    print("forced orbits",Counter(map(len,forced)),"total degree",sum(map(len,forced)),"dim covered by them",rk(forced)-1)
