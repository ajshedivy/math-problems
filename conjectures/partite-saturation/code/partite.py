"""Exact checker for PARTITE.md. Graph: parts = list of vertex lists; E = set of frozenset edges. Standalone."""
import itertools,sys
class G:
    def __init__(s,parts,E): s.parts=[list(p) for p in parts];s.E=set(map(frozenset,E))
    def n(s): return sum(map(len,s.parts))
def omega_at_least(V,E,m):
    if m<=0: return True
    V=list(V)
    for i in range(len(V)-m+1):
        if omega_at_least([w for w in V[i+1:] if frozenset((V[i],w)) in E],E,m-1): return True
    return False
def good(g,r):
    """g is K_r-free, k-partite, and still has K_{r-1} after deleting any two parts"""
    pt={v:i for i,p in enumerate(g.parts) for v in p};k=len(g.parts)
    assert len(pt)==g.n() and all(pt[a]!=pt[b] for a,b in map(tuple,g.E))
    if omega_at_least(pt,g.E,r): return False
    return all(omega_at_least([v for v in pt if pt[v] not in d],g.E,r-1) for d in itertools.combinations(range(k),2))
def from_non(sz,non):
    c=itertools.count();P=[[next(c) for _ in range(a)] for a in sz];non=set(map(frozenset,non))
    return G(P,[(a,b) for p,q in itertools.combinations(P,2) for a in p for b in q if frozenset((a,b)) not in non])
E75=[(2,1),(3,0),(3,1),(4,0),(4,1),(4,2),(5,0),(5,1),(5,2),(5,3),(6,0),(6,1),(6,3),(6,4),(7,0),(7,2),(7,3),(7,5),(7,6),(8,1),(8,2),(8,3),(8,4),(8,6),(8,7),(9,0),(9,2),(9,4),(9,5),(9,6),(9,7),(9,8)]
g75=G([[0,1],[2,3],[4,5],[6],[7],[8],[9]],E75)
g76=from_non([2]*7,[(0,10),(0,13),(1,2),(1,8),(2,8),(3,4),(3,12),(4,7),(5,9),(5,11),(6,9),(6,10),(7,13),(11,12)])
g87=from_non([3]+[2]*7,[(0,7),(0,9),(1,4),(1,6),(1,11),(2,3),(2,5),(2,14),(3,10),(4,11),(5,8),(5,13),(5,16),(6,10),(6,14),(7,9),(8,16),(12,13),(12,15),(13,15)])
g86=G([[0,1,2],[3,4,5],[6,7],[8],[9],[10],[11],[12]],[(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(5,0),(5,2),(6,1),(6,2),(6,3),(6,4),(6,5),(7,0),(7,1),(7,3),(7,4),(7,5),(8,0),(8,1),(8,2),(8,4),(8,5),(8,7),(9,1),(9,2),(9,4),(9,5),(9,6),(9,7),(9,8),(10,0),(10,1),(10,2),(10,3),(10,6),(10,8),(10,9),(11,0),(11,2),(11,3),(11,4),(11,6),(11,7),(11,8),(11,9),(11,10),(12,0),(12,1),(12,3),(12,5),(12,6),(12,7),(12,8),(12,9),(12,10),(12,11)])
g1110=from_non([3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2],[(13, 23), (11, 23), (18, 21), (19, 20), (3, 18), (0, 20), (3, 6), (0, 8), (1, 12), (4, 10), (6, 14), (8, 16), (16, 19), (14, 21), (9, 17), (7, 15), (5, 22), (2, 22), (5, 7), (2, 9), (11, 13), (15, 17), (4, 9), (1, 7), (10, 15), (12, 17)])
CH={9: ([[0, 1], [2, 3], [4, 5], [6, 7], [8, 9], [10, 11], [12, 13], [14, 15], [16, 17, 18]], [(0, 10), (0, 13), (1, 2), (1, 8), (2, 8), (3, 4), (3, 15), (4, 7), (5, 11), (5, 17), (6, 9), (6, 10), (7, 13), (9, 18), (11, 17), (12, 14), (12, 16), (14, 16), (15, 18)]), 13: ([[0, 1], [2, 3], [4, 5], [6, 7], [8, 9], [10, 11], [12, 13], [14, 15], [16, 17, 18], [19, 20], [21, 22, 23], [24, 25], [26, 27, 28]], [(0, 10), (0, 13), (1, 8), (1, 21), (2, 23), (2, 26), (3, 4), (3, 15), (4, 7), (5, 11), (5, 17), (6, 9), (6, 10), (7, 22), (8, 21), (9, 18), (11, 17), (12, 14), (12, 24), (13, 20), (14, 16), (15, 18), (16, 28), (19, 25), (19, 27), (20, 22), (23, 26), (24, 28), (25, 27)]), 15: ([[0, 1, 29], [2, 3], [4, 5], [6, 7], [8, 9], [10, 11], [12, 13], [14, 15], [16, 17, 18], [19, 20], [21, 22, 23], [24, 25], [26, 27, 28], [30, 31], [32, 33]], [(0, 10), (0, 13), (1, 8), (1, 21), (2, 23), (2, 26), (3, 4), (3, 15), (4, 7), (5, 11), (5, 17), (6, 9), (6, 10), (7, 22), (8, 21), (9, 18), (11, 17), (12, 24), (12, 33), (13, 20), (14, 16), (14, 31), (15, 18), (16, 28), (19, 25), (19, 27), (20, 22), (23, 26), (24, 28), (25, 27), (29, 30), (29, 32), (30, 32), (31, 33)])}
def join6(g,h):
    """Lemma A: (k1,r1)+(k2,r2) -> (k1+k2, r1+r2+1), 6 new vertices"""
    P=[[(0,v) for v in p] for p in g.parts];Q=[[(1,v) for v in p] for p in h.parts]
    P[0]+=['x1','y1'];P[1]+=['z1'];Q[0]+=['x2','y2'];Q[1]+=['z2'];R=P+Q
    U={'x1','y1','z1','x2','y2','z2'};UE=set(map(frozenset,[('x1','z1'),('x2','z2'),('y1','y2'),('z1','z2'),('y1','z2'),('z1','y2')]))
    E=set();n=len(P)
    for i,j in itertools.combinations(range(len(R)),2):
        for a in R[i]:
            for b in R[j]:
                f=frozenset((a,b))
                if a in U and b in U: ok=f in UE
                elif a in U or b in U: ok=True
                elif i<n<=j: ok=True
                elif j<n: ok=frozenset((a[1],b[1])) in g.E
                else: ok=frozenset((a[1],b[1])) in h.E
                if ok: E.add(f)
    return relabel(G(R,E))
def relabel(g):
    m={v:i for i,v in enumerate(v for p in g.parts for v in p)};return G([[m[v] for v in p] for p in g.parts],[tuple(m[v] for v in e) for e in g.E])
def grow(g,r):
    """Lemma B: (k,r,N) -> (k+2,r+1,N+2)"""
    E=set(g.E);V=[v for p in g.parts for v in p];pt={v:i for i,p in enumerate(g.parts) for v in p};e=None
    for a,b in itertools.combinations(V,2):
        f=frozenset((a,b))
        if pt[a]!=pt[b] and f not in E:
            if omega_at_least([v for v in V if v not in f and frozenset((v,a)) in E and frozenset((v,b)) in E],E,r-2): e=(a,b)
            else: E.add(f)
    a,b=e;x,y=len(V),len(V)+1
    assert omega_at_least([v for v in V if v not in e and frozenset((v,a)) in E and frozenset((v,b)) in E],E,r-2)
    E.add(frozenset(e));E|={frozenset((x,v)) for v in V if v!=a}|{frozenset((y,v)) for v in V if v!=b}
    return G(g.parts+[[x],[y]],E)
g21=G([[],[]],[]);g32=G([[0],[1],[2]],[])
def alpha_graph(g):
    """Prop 7: from (k,r') graph build K_{r'+1}-partite-saturated graph with independent transversal X; returns graph, X"""
    k=len(g.parts);n=g.n();X=list(range(n,n+k));E=set(g.E)
    for i,p in enumerate(g.parts):
        for j in range(k):
            if j!=i: E|={frozenset((v,X[j])) for v in p}
    return G([p+[X[i]] for i,p in enumerate(g.parts)],E),X
def saturate(g,r,X):
    V=[v for p in g.parts for v in p];pt={v:i for i,p in enumerate(g.parts) for v in p};E=set(g.E)
    for a,b in itertools.combinations(V,2):
        f=frozenset((a,b))
        if pt[a]!=pt[b] and f not in E and not omega_at_least([v for v in V if frozenset((v,a)) in E and frozenset((v,b)) in E],E,r-2): E.add(f)
    h=G(g.parts,E);assert not omega_at_least(V,E,r)
    for a,b in itertools.combinations(V,2):
        f=frozenset((a,b))
        if pt[a]!=pt[b] and f not in E: assert omega_at_least([v for v in V if frozenset((v,a)) in E and frozenset((v,b)) in E],E,r-2)
    assert not any(frozenset(c) in E for c in itertools.combinations(X,2))
    return h,sum(1 for e in E if len(e&set(X))==1)
if __name__=='__main__':
    B={}
    def put(k,r,g,how):
        if (k,r) not in B or g.n()<B[k,r][0].n():
            assert good(g,r),(k,r,how);B[k,r]=(g,how)
    put(2,1,g21,'empty');put(3,2,g32,'3 vertices')
    put(7,5,g75,'explicit');put(7,6,g76,'explicit');put(8,7,g87,'explicit');put(8,6,g86,'explicit')
    assert g1110.n()==24 and good(g1110,10);print('(11,10,24) ok')
    for k,(P,non) in CH.items():
        non=set(map(frozenset,non));g=G(P,[(a,b) for p,q in itertools.combinations(P,2) for a in p for b in q if frozenset((a,b)) not in non])
        assert 2*g.n()==5*k-7 and good(g,k-1);print((k,k-1,g.n()),'ok',flush=True)
    R=int(sys.argv[1]) if len(sys.argv)>1 else 10
    ch=True
    while ch:
        ch=False
        for (k,r),(g,_) in list(B.items()):
            if r>=2 and r+1<=R and ((k+2,r+1) not in B or B[k+2,r+1][0].n()>g.n()+2): put(k+2,r+1,grow(g,r),f'grow({k},{r})');ch=True
            for (l,s),(h,_) in list(B.items()):
                if r+s+1<=R and ((k+l,r+s+1) not in B or B[k+l,r+s+1][0].n()>g.n()+h.n()+6): put(k+l,r+s+1,join6(g,h),f'join({k},{r};{l},{s})');ch=True
    for (k,r) in sorted(B,key=lambda t:(t[1],t[0])):
        if 3<=r<k<2*r-1:
            g,how=B[k,r];c=4*r-k-2;print(f'k={k} r={r} N={g.n()} conj={c} saves={c-g.n()} {how}')
            assert g.n()<c or k==2*r-2 or (k,r) in((5,4),(6,5))
    for r in range(3,R+1): 
        for k in range(r+1,2*r-1): assert (k,r) in B
    print('Conjecture 24:')
    for (k,r1) in sorted(B,key=lambda t:(t[1],t[0])):
        r=r1+1
        if 5<r<k<2*r-4 and r<=R-1:
            h,X=alpha_graph(B[k,r1][0]);_,e=saturate(h,r,X);c=(k-1)*(4*r-k-6);print(f'k={k} r={r} edges={e} conj={c}');assert e<c and e==(k-1)*B[k,r1][0].n()
    print('ALL OK')
