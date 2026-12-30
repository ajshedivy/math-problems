import sys,os,random
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from check_cover import check,parse
from itertools import combinations
random.seed(1)
def ok(n,B,*a):
    e,i=check(B,*a); assert not e,(n,e); print("accepts",n,i)
def bad(n,B,*a):
    e,_=check(B,*a); assert e,n; print("rejects",n,"->",e[0])
fano=[[(i+d)%7+1 for d in(0,1,3)] for i in range(7)]
ok("Fano C(7,3,2)=7",fano,7,3,2,7)
# extended quadratic-residue (Golay) codes -> Steiner systems
def qr(p,q):
    # rows: cyclic shifts of residues+0 with parity, span over GF(2) (p=23)
    Q={x*x%p for x in range(1,p)}
    g=sum(1<<x for x in range(p) if x not in Q and x)  # nonresidues idempotent, odd weight 11
    rows=[]
    for s in range(p):
        r=sum(1<<((x+s)%p) for x in range(p) if g>>x&1)
        if bin(r).count("1")%2: r|=1<<p
        rows.append(r)
    basis=[]
    for r in rows:
        for b in basis: r=min(r,r^b)
        if r: basis.append(r)
    C=[0]
    for b in basis: C+= [c^b for c in C]
    return [[i+1 for i in range(p+1) if c>>i&1] for c in C if c.bit_count()==8]
O=qr(23,2); ok("S(5,8,24), 759 octads",O,24,8,5,759)
# S(5,6,12): derive from the octads: 12 points of a dodecad meeting octads in 6
S=[set(o) for o in O]
D=next(a^b for a,b in combinations(S,2) if len(a^b)==12)
m={p:i+1 for i,p in enumerate(sorted(D))}
H=[[m[p] for p in o&D] for o in S if len(o&D)==6]
ok("S(5,6,12), 132 hexads",H,12,6,5,132)
ok("all 6-subsets of 9, t=5",[list(c) for c in combinations(range(1,10),6)],9,6,5,84)
bad("Fano minus a block",fano[1:],7,3,2)
bad("wrong count",fano,7,3,2,8)
bad("S(5,8,24) with one point changed",[sorted((set(O[0])-{O[0][0]})|{next(x for x in range(1,25) if x not in O[0])})]+O[1:],24,8,5,759)
bad("point 0",[[0]+fano[0][1:]]+fano[1:]+[fano[0]],7,3,2)
bad("point v+1",fano+[[1,2,8]],7,3,2)
bad("repeated point",fano+[[1,1,2]],7,3,2)
bad("short block",fano+[[1,2]],7,3,2)
for f,v,k,t in((sys.argv[1],36,5,3),(sys.argv[2],21,6,5)):
    B=parse(open(f).read()); n=0
    for i in range(len(B)):  # deleting any one block: how many are redundant?
        if i%(1 if v==36 else 37)==0:
            n+= not check(B[:i]+B[i+1:],v,k,t)[0]
    print(f"{os.path.basename(f)}: single-block deletions tested, still a cover in {n} cases")
    for _ in range(20):
        i=random.randrange(len(B)); C=[list(x) for x in B]; j=random.randrange(k)
        C[i][j]=random.choice([p for p in range(1,v+1) if p not in C[i]])
        e,_x=check(C,v,k,t); print("  mutated block",i+1,"->","rejected" if e else "still covers",e[:1])
