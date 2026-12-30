"""Exact proof check (no solver) of beta_2(k,k-1) <= (5k-7)/2 for all odd k >= 17.  See PARTITE.md, Theorem 4.
H = graph of cross non-edges. A 'transversal missing D' = independent set of H with one vertex in each part outside D."""
import itertools
PARTS = [[0, 1], [2, 3], [4, 5], [6, 7], [8, 9], [10, 11], [12, 13], [14, 15], [16, 17, 18], [19, 20], [21, 22, 23], [24, 25], [26, 27, 28], [29, 30], [31, 32, 33], [34, 35], [36, 37, 38]]
H = [(0, 10), (0, 13), (1, 8), (1, 22), (2, 28), (2, 32), (3, 4), (3, 15), (4, 7), (5, 11), (5, 17), (6, 9), (6, 10), (7, 23), (8, 22), (9, 18), (11, 38), (12, 16), (12, 27), (13, 20), (14, 26), (14, 33), (15, 18), (16, 27), (17, 35), (19, 31), (19, 37), (20, 23), (21, 25), (21, 32), (24, 26), (24, 30), (25, 28), (29, 34), (29, 36), (30, 33), (31, 37), (34, 36), (35, 38)]
W = (31, 19, 37, 29, 34)

def opC(PP,H,W):
    a,b,c,d,e=W;n=sum(map(len,PP));p1,p2,q1,q2,q3=range(n,n+5);rm={frozenset(x) for x in((a,b),(a,c),(d,e))}
    assert rm<=H
    new=(H-rm)|{frozenset(x) for x in((a,p1),(a,q1),(p1,q1),(b,q2),(c,q2),(d,q3),(q3,p2),(p2,e))}
    return PP+[[p1,p2],[q1,q2,q3]],new,(c,b,q2,a,p1)
def traces(PP,H,W):
    """T[D] for |D|<=2: all W-traces (bitmasks) of transversals missing D, independent in H minus ab,ac,bc,de. Plain exhaustive DP over parts."""
    a,b,c,d,e=W;rm={frozenset(x) for x in((a,b),(a,c),(b,c),(d,e))};assert rm<=H
    N=sum(map(len,PP));nb=[0]*N
    for x in H-rm:
        u,v=x;nb[u]|=1<<v;nb[v]|=1<<u
    order=list(range(len(PP)));last={}
    # state: (missing set, forbidden future vertices, trace)
    st={((),0,0)};left=(1<<N)-1
    for i in order:
        for v in PP[i]: left&=~(1<<v)
        ns=set()
        for D,F,t in st:
            if len(D)<2: ns.add((D+(i,),F&left,t))
            for v in PP[i]:
                if not F>>v&1: ns.add((D,(F|nb[v])&left,t|(1<<W.index(v) if v in W else 0)))
        st=ns
    T={D:set() for r in range(3) for D in itertools.combinations(order,r)}
    for D,F,t in st: T[D].add(t)
    return frozenset(T[()]),frozenset(frozenset(T[D]) for D in T if len(D)==1),frozenset(frozenset(T[D]) for D in T if len(D)==2)
bad=lambda t:(t&3==3) or (t&5==5) or (t&6==6) or (t&24==24)     # uses one of the edges ab,ac,bc,de
good=lambda P:all(all(map(bad,T)) for T in P[1]) and all(not all(map(bad,T)) for T in P[2])
def f(T,ps,qs):
    o=set()
    for t in T:
        A,B,C,D,E=[t>>i&1 for i in range(5)]
        for p in ps:
            for q in qs:
                if q=='q1' and (A or p=='p1') or q=='q3' and (D or p=='p2') or p=='p2' and E: continue
                o.add(C|B<<1|(q=='q2')<<2|A<<3|(p=='p1')<<4)
    return frozenset(o)
PP_,QQ_,NO=('p1','p2'),('q1','q2','q3'),(None,)
def step(P):
    T0,T1,T2=P
    return (f(T0,PP_,QQ_),frozenset({f(T,PP_,QQ_) for T in T1}|{f(T0,NO,QQ_),f(T0,PP_,NO)}),
      frozenset({f(T,PP_,QQ_) for T in T2}|{f(T,NO,QQ_) for T in T1}|{f(T,PP_,NO) for T in T1}|{f(T0,NO,NO)}))
H=set(map(frozenset,H));PP=PARTS;pt={v:i for i,p in enumerate(PP) for v in p}
assert len(PP)==17 and len(pt)==39 and all(pt[a]!=pt[b] for a,b in map(tuple,H))
assert not any(set(x)&{W[0],W[2]} and not set(x)<=set(W[:3]) for x in H)   # not needed for the argument, only information
P=traces(PP,H,W);hist=[]
X=(PP,H,W)
for i in range(3):   # cross-check of the transfer rule on real graphs
    X=opC(*X);Q=traces(*X);R=step(P if i==0 else R);assert Q==R;print('transfer rule = direct count at k =',len(X[0]),'N =',sum(map(len,X[0])))
while P not in hist: assert good(P);hist.append(P);P=step(P)
print('all profiles good; profile',len(hist),'= profile',hist.index(P),': good for every number of steps')
