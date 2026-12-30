"""4-differential poset in which U_3 : Z^{P3} -> Z^{P4} has 2-torsion in its cokernel. Integers only."""
import sys
from itertools import combinations
r=4
def finish(level,elems):        # elems: list of tuples (lower covers) in next rank; add elements covering one x only
    n=len(level)
    up=[sum(x in e for e in elems) for x in range(n)]
    out=list(elems)
    for x in range(n):
        k=len(level[x])+r-up[x]; assert k>=0,(x,k)
        out+=[(x,)]*k
    return [tuple(sorted(e)) for e in out]
P0=[()]
P1=[(0,)]*4                                            # points 0,1,2,3 ; every element = tuple of lower covers
P2=finish(P1,[(i,j) for i,j in combinations(range(4),2)])
over=lambda P,z:[x for x,e in enumerate(P) if z in e]
star=over(P2,0)                                        # the 5 elements over the point 0
E3=[(a,b) for a,b in combinations(star,2)]             # split: all pairs   (this is H)
E3+=[tuple(over(P2,i)) for i in (1,2,3)]               # not split
P3=finish(P2,E3); H=set(range(10))
E4=[]
for z in range(len(P2)):
    S=over(P3,z)
    if z not in star: E4.append(tuple(S)); continue
    h=[x for x in S if x in H]; extra=[x for x in S if x not in H]
    assert len(h)==4 and len(extra)<=3
    fac=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
    for t in range(3):
        for a,b in fac[t]: E4.append((h[a],h[b])+((extra[t],) if t<len(extra) else ()))
    if len(extra)>1: E4.append(tuple(extra))
P4=finish(P3,E4)
P=[P0,P1,P2,P3,P4]
def common(level):              # number of common lower covers
    s=[set(e) for e in level]
    return lambda x,y:len(s[x]&s[y])
def is_diff(level,nxt):
    n=len(level);U=[0]*n
    for b,e in enumerate(nxt):
        for x in e: U[x]|=1<<b
    c=common(level)
    return all(bin(U[x]&U[y]).count('1')==c(x,y)+(r if x==y else 0) for x in range(n) for y in range(x,n))
def rank(rows,p):
    rows=[r_[:] for r_ in rows];rk=0
    for c in range(len(rows[0])):
        q=next((i for i in range(rk,len(rows)) if rows[i][c]%p),None)
        if q is None: continue
        rows[rk],rows[q]=rows[q],rows[rk];iv=pow(rows[rk][c],-1,p);rows[rk]=[v*iv%p for v in rows[rk]]
        for i in range(rk+1,len(rows)):
            f=rows[i][c]%p
            if f: rows[i]=[(v-f*w)%p for v,w in zip(rows[i],rows[rk])]
        rk+=1
        if rk==len(rows):break
    return rk
if __name__=='__main__':
    print('rank sizes',[len(q) for q in P])
    print('4-differential in ranks 0..3:',[is_diff(P[i],P[i+1]) for i in range(4)])
    print('H-elements below each element of rank 4:',sorted({len(H&set(e)) for e in P4}))
    U3=[[int(x in e) for e in P4] for x in range(len(P3))]
    print('rank U_3 mod 2:',rank(U3,2),' mod 10007:',rank(U3,10007),' p_3 =',len(P3))
    DU=[[sum(1 for x in e if x in f)+(r if i==j else 0) for j,f in enumerate(P4)] for i,e in enumerate(P4)]
    print('rank DU_4 mod 2:',rank(DU,2),' (a Smith form over Z[t] of DU_4+tI needs %d)'%len(P3))
    if sys.argv[1:]==['dump']: print(repr([P1,P2,P3,P4]))
