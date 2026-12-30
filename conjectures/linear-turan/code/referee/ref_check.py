# Referee checker, written from the definitions in arXiv:2612.46824v1 (subhypergraph containment, not induced).
# Generic: embed a pattern hypergraph F into H as a (not nec. induced) subhypergraph by mapping VERTICES injectively.
import itertools as I
def embeds(F,H):
    H=[frozenset(h) for h in H]; F=[tuple(f) for f in F]
    def rec(i,phi,used):
        if i==len(F): return True
        f=F[i]; fixed={phi[x] for x in f if x in phi}; free=[x for x in f if x not in phi]
        for h in H:
            if h in used or not fixed<=h: continue
            rest=h-fixed
            if len(rest)!=len(free) or rest & set(phi.values()): continue
            # which new pattern vertices matter: all assignments, but degree-1 pattern vertices are interchangeable
            imp=[x for x in free if sum(x in g for g in F)>1]; oth=[x for x in free if x not in imp]
            for t in I.permutations(sorted(rest),len(imp)):
                p=dict(phi); p.update(zip(imp,t)); p.update(zip(oth,sorted(rest-set(t))))
                if rec(i+1,p,used|{h}): return True
        return False
    return rec(0,{},frozenset())
def path(k,r):   # vertices 0..k(r-1); consecutive edges share one endpoint
    return [tuple(range(i*(r-1),i*(r-1)+r)) for i in range(k)]
def tri(r):
    m=r-2; c=100
    return [(0,1)+tuple(range(c,c+m)),(1,2)+tuple(range(c+m,c+2*m)),(2,0)+tuple(range(c+2*m,c+3*m))]
P4pp=[(1,2,3),(3,4,5),(5,6,7),(7,8,9),(3,10,11)]
P4p=[(1,2,3),(3,4,5),(5,6,7),(7,8,9),(5,10,11)]
Hs=[(1,2,3),(3,4,5),(5,6,7),(7,8,9),(9,10,1),(1,6,11),(5,12,10),(2,12,8),(8,4,11)]
def linear(H): return all(len(set(a)&set(b))<=1 for a,b in I.combinations(H,2))
if __name__=="__main__":
    # positive controls: every pattern embeds in itself; Hstar claims of the paper
    for F in (path(5,3),path(5,4),tri(3),tri(4),P4pp): assert embeds(F,F)
    print("H*: linear",linear(Hs),"C3",embeds(tri(3),Hs),"P5",embeds(path(5,3),Hs),"P4''",embeds(P4pp,Hs))
    for r in (3,4,5,6):
        G=[tuple((i,j) for j in range(r)) for i in range(r)]+[tuple((i,j) for i in range(r)) for j in range(r)]
        n=r*r; print("grid",r,"linear",linear(G),"unif",all(len(set(g))==r for g in G),"C3",embeds(tri(r),G),"P4",embeds(path(4,r),G),
          "P5",embeds(path(5,r),G),"e",len(G),"bound",3*n/(3*r-5),"n>=5r-4",n>=5*r-4,"violates",len(G)*(3*r-5)>3*n)
    P=[frozenset(c) for c in I.combinations(range(6),2)]
    Q=[t for t in I.combinations(P,3) if len(frozenset().union(*t))==6]
    print("GQ22 pts",len(P),"lines",len(Q),"linear",linear(Q),"C3",embeds(tri(3),Q),"P4''",embeds(P4pp,Q),"P4'",embeds(P4p,Q),"P5",embeds(path(5,3),Q),"bound",45/4)
