"""Exhaustive checks for the paper "Linear Turan numbers for a triangle together with a short path"
(papers/linear-turan).  Needs the nauty tools (Debian/Ubuntu names nauty-shortg, nauty-geng).

  python3 equality_enum.py 4 11 P5      connected linear 4-graphs without C3 and P5, up to 11 lines
  python3 equality_enum.py 5 10 P5      the same for r=5, up to 10 lines
  python3 equality_enum.py 3 11 P4pp    connected linear 3-graphs without C3 and P4'', up to 11 lines
  python3 equality_enum.py graphs       Proposition 6.3 for small regular graphs

Systems are grown one line at a time and reduced up to isomorphism.  Points of degree 1 are not
stored: a system is the list of its points of degree >= 2, each a list of lines.  For every system
the program asserts r|E| <= 2n (or |E| <= n), prints the systems with equality ("EQ"), and asserts
Proposition 6.1 for all points of degree >= 3 when every line has two points of degree >= 2.
bestX is the largest r|E|-2n (or |E|-n) over all systems with that number of lines.
"""
import sys,subprocess
from itertools import combinations
from collections import defaultdict,Counter
r,M,mode=(0,0,'') if sys.argv[1]=='graphs' else (int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
def g6bits(n,edges):
    nb=n*(n-1)//2; b=bytearray(nb)
    for i,j in edges:
        if i>j:i,j=j,i
        b[j*(j-1)//2+i]=1
    while len(b)%6: b.append(0)
    assert n<=62
    return chr(63+n)+''.join(chr(63+int(''.join(map(str,b[k:k+6])),2)) for k in range(0,len(b),6))
def dec(s,m):
    n=ord(s[0])-63; bits=''.join(format(ord(c)-63,'06b') for c in s[1:])
    pts=[[] for _ in range(n-m)]
    for j in range(m,n):
        for i in range(m):
            if bits[j*(j-1)//2+i]=='1': pts[j-m].append(i)
    return pts   # points of degree>=2 as lists of lines
def adj(pts,m):
    A=[0]*m
    for p in pts:
        for a in p:
            for b in p:
                if a!=b: A[a]|=1<<b
    return A
def hasP5(A,m):   # is there an induced path on five vertices?
    def bits(x):
        while x:
            b=x&-x; yield b.bit_length()-1; x^=b
    # c is the middle vertex, b and d its neighbours on the path
    for c in range(m):
        for b in bits(A[c]):
            for d in bits(A[c]&~A[b]):
                if d<=b: continue
                Ea=A[b]&~A[c]&~A[d]&~(1<<c)&~(1<<d)
                Ee=A[d]&~A[c]&~A[b]&~(1<<c)&~(1<<b)
                for a in bits(Ea):
                    if Ee&~A[a]&~(1<<a): return True
    return False
def hasP4pp(pts,A,m):
    for p in pts:
        if len(p)<3: continue
        for e1,e2,e5 in ((x,y,z) for x in p for y in p for z in p if len({x,y,z})==3):
            for e3 in range(m):
                if A[e2]>>e3&1 and e3 not in p and not A[e1]>>e3&1 and not A[e5]>>e3&1:
                    for e4 in range(m):
                        if A[e3]>>e4&1 and e4 not in(e1,e2,e5) and not (A[e1]|A[e2]|A[e5])>>e4&1: return True
    return False
def tests(pts,m,stat):
    A=adj(pts,m); on=[[p for p in range(len(pts)) if a in pts[p]] for a in range(m)]
    n=len(pts)+sum(r-len(o) for o in on)
    X=(r*m-2*n) if mode=='P5' else (m-n)
    stat['max',X]+=1
    if X==0: stat['eq m=%d n=%d degs=%s triangle-free=%s'%(m,n,sorted(Counter(map(len,pts)).items()),all(len(p)==2 for p in pts))]+=1; print('EQ',m,n,pts)
    assert X<=0
    if mode=='P5' and r>=4 and all(len(o)>=2 for o in on):
        stat['M']+=1
        for p in pts:
            if len(p)>=3:
                sz=sorted((sum(len(pts[q])-1 for q in on[a] if pts[q] is not p) for a in p),reverse=True)
                stat['Mdeg3']+=1
                assert not(sz[0]>=r-1 and sz[1]>=r-1 and sz[2]>=r-2),(pts,sz)
                stat['closest',tuple(sz[:3])]+=1

def graphs():
    for r,top in ((2,12),(3,16),(4,14),(5,14),(6,15)):
        for n in range(2*r,top+1):
            if r*n%2: continue
            out=subprocess.run(['nauty-geng','-c','-t','-q',f'-d{r}',f'-D{r}',str(n)],capture_output=True,text=True)
            assert out.returncode==0,out.stderr
            tot=good=0
            for s in out.stdout.split():
                bits=''.join(format(ord(c)-63,'06b') for c in s[1:]); A=[0]*n; k=0
                for j in range(n):
                    for i in range(j):
                        if bits[k]=='1': A[i]|=1<<j; A[j]|=1<<i
                        k+=1
                tot+=1; good+=not hasP5(A,n)
            expected=(n==2*r)+(r%2==0 and 2*n==5*r)
            print(f'r={r} n={n}: {tot} connected triangle-free r-regular graphs, {good} without induced P5')
            assert good==expected
if sys.argv[1]=='graphs': graphs(); sys.exit()
level=[[]] # one line
stat=Counter(); 
for m in range(2,M+1):
    cand=defaultdict(set)
    for pts in level:
        k=m-1; deg=[sum(a in p for p in pts) for a in range(k)]
        opts=[(tuple(p),i) for i,p in enumerate(pts)]+[((a,),None) for a in range(k) if deg[a]<r]
        A0=adj(pts,k)
        # new line = nonempty set of <=r pairwise noncollinear points
        masks=[sum(1<<a for a in o[0]) for o in opts]
        def rec(i,ch,used,bad):
            if ch:
                new=[list(p) for p in pts]
                for c in ch:
                    o=opts[c]
                    if o[1] is None: new.append([o[0][0],k])
                    else: new[o[1]].append(k)
                A=adj(new,m)   # noncollinear points were chosen so that no C3 arises
                yield new,A
            if len(ch)==r: return
            for j in range(i,len(opts)):
                if masks[j]&bad: continue
                nb=bad|masks[j]
                for a in opts[j][0]: nb|=A0[a]
                yield from rec(j+1,ch+[j],used|masks[j],nb)
        for new,A in rec(0,[],0,0):
            if mode=='P5':
                if hasP5(A,m): continue
            elif hasP4pp(new,A,m): continue
            N=m+len(new)
            cand[N].add(g6bits(N,[(a,m+i) for i,p in enumerate(new) for a in p]))
    level=[]
    for N,S in cand.items():
        out=subprocess.run(['nauty-shortg','-q','-f'+'a'*m],input='\n'.join(S)+'\n',capture_output=True,text=True)
        assert out.returncode==0,out.stderr
        level+=[dec(s,m) for s in out.stdout.split()]
    stat=Counter()
    for pts in level: tests(pts,m,stat)
    print(m,len(level),'bestX',max(k[1] for k in stat if k[0]=='max'),{k:v for k,v in stat.items() if k[0]!='max'},flush=True)
