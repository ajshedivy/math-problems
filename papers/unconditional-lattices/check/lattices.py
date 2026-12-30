# Independent rebuild, written from the text of the paper only. usage: lattices.py M|L3|small PRIME...
import itertools as it, sys, random
def C(S):
    S=sorted(S); return [frozenset((k,s) for k,s in zip(S,v) if s) for v in it.product((0,1,-1),repeat=len(S)) if any(v)]
def buildM(d,A):
    E=['0']
    for i in range(1,d+1):
        B=set(range(1,d+1))-{i}-A[i]
        for e in(1,-1): E+=[(i,e,'a',a) for a in C(A[i])]+[(i,e,'m',frozenset())]+[(i,e,'b',b) for b in C(B)]
    return E
def leM(f,g):
    if f=='0':return True
    if g=='0' or f[:2]!=g[:2]:return False
    return f[3]<=g[3] if f[2]==g[2] else f[2]+g[2] in('am','ab','mb')
def sM(j,f):
    if f=='0':return f
    i,e,t,a=f
    return (i,-e if i==j else e,t,frozenset((k,-s if k==j else s) for k,s in a))
def rkM(f,A): return 0 if f=='0' else {'a':len(f[3]),'m':len(A[f[0]])+1,'b':len(A[f[0]])+1+len(f[3])}[f[2]]
def pf(cols,V):
    return [frozenset(zip(c,v)) for r in range(len(cols)+1) for c in it.combinations(cols,r) for v in it.product(*(V[k] for k in c))]
def rankp(cols,p):
    piv={};r=0
    for c in cols:
        c=dict(c)
        while c:
            m=max(c)
            if m not in piv:
                iv=pow(c[m],-1,p); piv[m]={k:v*iv%p for k,v in c.items()}; r+=1; break
            q=c[m]
            for k,v in piv[m].items():
                w=(c.get(k,0)-q*v)%p
                if w: c[k]=w
                else: c.pop(k,None)
    return r
def betti(X,up,p):
    X=sorted(X); S=set(X); lev=[[()],[(x,) for x in X]]
    while lev[-1]:
        lev.append([c+(y,) for c in lev[-1] for y in up[c[-1]]&S])
    lev.pop(); rk=[0]
    for k in range(1,len(lev)):
        ix={c:n for n,c in enumerate(lev[k-1])}
        rk.append(rankp(({ix[c[:i]+c[i+1:]]:(1 if i%2==0 else p-1) for i in range(k)} for c in lev[k]),p))
    rk.append(0)
    return [len(lev[k])-rk[k]-rk[k+1] for k in range(len(lev))]   # index k = degree k-1
def test(name,E,le,acts,rk,d,ps,lattice=True,cm=True):
    E=sorted(E,key=rk); n=len(E); ix={q:i for i,q in enumerate(E)}; T=n; N=n+1
    R=[rk(q) for q in E]+[d+1]
    up=[{j for j in range(n) if j!=i and R[j]>R[i] and le(E[i],E[j])}|{T} for i in range(n)]+[set()]
    dn=[set() for _ in range(N)]
    for i in range(N):
        for j in up[i]: dn[j].add(i)
    cov=[(i,j) for i in range(N) for j in up[i] if not(up[i]&dn[j])]
    out={}; 
    assert all(R[j]==R[i]+1 for i,j in cov); assert all(up[i] for i in range(n)); assert all(dn[i] for i in range(1,N))
    if lattice:
        db=[sum(1<<a for a in dn[i]|{i}) for i in range(N)]
        for a in range(N):
            for b in range(a):
                c=db[a]&db[b]; assert db[c.bit_length()-1]==c  # greatest common lower bound
    S=[[ix[f(q)] for q in E]+[T] for f in acts]
    CS=set(cov)
    for s in S:
        assert any(s[i]!=i for i in range(N)) and all(s[s[i]]==i for i in range(N)) and {(s[a],s[b]) for a,b in cov}==CS
    assert all(s[t[i]]==t[s[i]] for s in S for t in S for i in range(N))
    for r in range(d+1):
        for I in it.combinations(range(d),r):
            LI={x for x in range(N) if all(S[i][x]==x for i in I)}
            def c(x):
                for i in I:x=S[i][x]
                return x
            assert LI=={x for x in range(N) if c(x)==x}
            # graded of rank d+1-|I|: longest and shortest maximal chains agree
            lo={};hi={}
            for x in sorted(LI,reverse=True):
                u=up[x]&LI; cv=[y for y in u if not(dn[y]&u)]
                lo[x]=min((lo[y]+1 for y in cv),default=0); hi[x]=max((hi[y]+1 for y in cv),default=0)
            assert all(lo[x]==hi[x] for x in LI) and lo[0]==d+1-r
    from collections import Counter
    sup=Counter(''.join(str(j+1) for j in range(d) if S[j][x]!=x) for x in range(N))
    miss=[''.join(map(str,I)) for r in range(1,d+1) for I in it.combinations(range(1,d+1),r) if ''.join(map(str,I)) not in sup]
    print(name,'n',N,'ranks',[R.count(r) for r in range(d+2)],'cov',len(cov),'pairs',sum(map(len,up)),'missing',miss,dict(sup),flush=True)
    if cm:
      for p in ps:
        bad=[]
        for x in range(N):
            if min(s[x] for s in S)<x: continue
            for y in up[x]:
                b=betti(up[x]&dn[y],up,p); g=R[y]-R[x]-2
                if len(b)!=g+2 or any(b[:-1]): bad.append((R[x],R[y],b))
                if x==0 and y==T: top=b
        print('  p',p,'bad intervals',bad[:4],len(bad),'top',top,flush=True)
def Mtest(d,A,ps):
    test(f'M d={d}',buildM(d,A),leM,[lambda f,j=j:sM(j,f) for j in range(1,d+1)],lambda f:rkM(f,A),d,ps)
def gen(d,A):
    G=list(it.product((1,-1),repeat=d)); Z=pf(range(d),[G]*d)
    E=[(f,z) for f in buildM(d,A) for z in Z if rkM(f,A)+len(z)<=d]
    act=[lambda q,j=j:(sM(j,q[0]),frozenset((k,g[:j-1]+(-g[j-1],)+g[j:]) for k,g in q[1])) for j in range(1,d+1)]
    return E,(lambda p,q:p[1]<=q[1] and leM(p[0],q[0])),act,lambda q:rkM(q[0],A)+len(q[1])
def small(delete):
    A={1:{2},2:{3},3:{1}}; B={1:3,2:1,3:2}
    T=lambda f:set() if f=='0' else {'a':A[f[0]],'m':A[f[0]]|{f[0]},'b':{1,2,3}}[f[2]]
    V={k:list(it.product((1,-1),repeat=2)) for k in(1,2,3)}; V[4]=[(0,1),(0,-1)]
    E=[(f,z) for f in buildM(3,A) for z in pf([1,2,3,4],V) if not T(f)&{k for k,_ in z}]
    le=lambda p,q:p[1]<=q[1] and leM(p[0],q[0])
    if delete:
        D=[]
        for f,z in E:
            w=dict(z);dom=set(w)
            e=lambda k:w[k][0]
            h=lambda k:w[k][1]
            if f=='0' and dom=={1,2,3} and h(1)==h(2)==h(3): D.append((f,z))
            if f!='0' and f[2]=='a':
                i,ep=f[:2]
                if i==1 and dom=={1,3} and e(1)==ep and h(1)==h(3): D.append((f,z))
                if i==2 and dom=={1,2} and e(2)==-ep and h(1)!=h(2): D.append((f,z))
                if i==3 and dom=={2,3} and e(3)==-ep and h(2)!=h(3): D.append((f,z))
        up=[q for q in E if q not in D and any(le(p,q) for p in D)]
        print('deleted',len(D),'above',len(up),{len(q[1])+len(T(q[0])) for q in up}); X=set(D)|set(up); E=[q for q in E if q not in X]
    def a(j,q):
        f,z=q
        return sM(j,f),frozenset((k,(-e if k==j else e,-h if j==4 else h)) for k,(e,h) in z)
    return E,le,[lambda q,j=j:a(j,q) for j in(1,2,3,4)],lambda q:len(T(q[0]))+len(q[1])
if __name__=='__main__':
    w=sys.argv[1]; ps=list(map(int,sys.argv[2:]))
    if w=='M':
        Mtest(3,{1:{2},2:{3},3:{1}},ps); Mtest(3,{1:set(),2:{1,3},3:{1}},ps); Mtest(4,{1:{2},2:{3},3:{1},4:{1}},ps); Mtest(4,{1:{2},2:{1},3:{1},4:{1}},ps); Mtest(4,{1:{4},2:{3},3:{2},4:{1}},ps); Mtest(4,{1:{2,3,4},2:set(),3:{1,2},4:{1}},ps)
    if w=='L3':
        for A in ({1:{2},2:{3},3:{1}},{1:set(),2:{1,3},3:{1}}): test('L d=3',*gen(3,A),3,ps)
    if w=='small':
        for D in(0,1): test('small',*small(D),4,ps)
