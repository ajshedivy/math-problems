# structured sweep: affine-plane sub-incidence structures + subgroup of their automorphisms -> orbit SA -> polish
import random,subprocess,sys,os,time,threading
from concurrent.futures import ThreadPoolExecutor
from gf import GF
from table import R
from check import check
W,total,qs=int(sys.argv[1]),float(sys.argv[2]),list(map(int,sys.argv[3].split(",")))
lo,hi=int(sys.argv[4]),int(sys.argv[5]); PT=float(sys.argv[6]) if len(sys.argv)>6 else 8;FP=float(sys.argv[7]) if len(sys.argv)>7 else .5
random.seed(os.getpid()*7+int(time.time()));F={q:GF(q) for q in qs};os.makedirs("tmp",exist_ok=True)
def orbits(gens,N):
    seen=[-1]*N;o=[]
    for i in range(N):
        if seen[i]<0:
            st=[i];seen[i]=len(o);c=[i]
            while st:
                x=st.pop()
                for g in gens:
                    y=g[x]
                    if seen[y]<0:seen[y]=len(o);st.append(y);c.append(y)
            o.append(c)
    return o
def pick(orbs,k):
    random.shuffle(orbs);s=[]
    for o in orbs:
        if len(s)+len(o)<=k:s+=o
    return sorted(s)
def make(q,target):
    G=F[q];A,M=G.A,G.M
    # generators: (lam,mu,c,d)
    gens=[]
    transl=random.choice([1,1,1,0]) if q in(8,9,16) else 1
    B=G.basis if transl else random.sample(G.basis,random.randint(1,len(G.basis)))
    for d in B:gens.append((1,1,0,d))
    for _ in range(random.choice([0,1,1,1,2])):
        gens.append((random.randrange(1,q),random.randrange(1,q),0,0))
    if random.random()<.25:gens.append((1,1,random.choice(G.basis),0))
    if random.random()<.25:gens.append((1,1,0,0)) # noop
    dual=random.random()<.35
    fx=[[M[l][x] for x in range(q)] for l,mu,c,d in gens]
    fm=[[M[G.inv[l]][A[M[mu][m]][c]] for m in range(q)] for l,mu,c,d in gens]
    ex=random.choice([0,0,0,1,1,2,3,4,5,6]) 
    nb=(target-ex)//q
    if dual:
        a=nb//2;allg=fx+fm;X=pick(orbits(allg,q),a);S=X[:]
    else:
        a=nb//2+random.choice([-1,0,0,0,1,1,-2,2]);a=max(1,min(q,a));b=max(1,min(q,nb-a))
        X=pick(orbits(fx,q),a);S=pick(orbits(fm,q),b)
    if not X or not S:return None
    nX,nS=len(X)*q,len(S)*q;ix={x:i for i,x in enumerate(X)};im={m:i for i,m in enumerate(S)}
    # extras: permuted like points at infinity of slopes or of x, or fixed
    extra=target-nX-nS
    if extra<0 or extra>q+6:return None
    pools=[('x',o) for o in orbits(fx,q)]+[('m',o) for o in orbits(fm,q)]
    random.shuffle(pools);E=[];left=extra
    if not dual and random.random()<.5:
        for t,o in pools:
            if len(o)<=left:E+=[(t,z) for z in o];left-=len(o)
    E+=[('f',i) for i in range(left)]
    ie={e:i for i,e in enumerate(E)};n=nX+nS+len(E)
    P=[]
    for (l,mu,c,d),gx,gm in zip(gens,fx,fm):
        p=[0]*n
        for i,x in enumerate(X):
            for y in range(q):p[i*q+y]=ix[gx[x]]*q+A[A[M[mu][y]][M[c][x]]][d]
        for i,m in enumerate(S):
            for b in range(q):p[nX+i*q+b]=nX+im[gm[m]]*q+A[M[mu][b]][d]
        for i,(t,z) in enumerate(E):p[nX+nS+i]=nX+nS+(i if t=='f' else ie[(t,gx[z] if t=='x' else gm[z])])
        P.append(p)
    if dual:
        p=list(range(n))
        for i in range(len(X)):
            for y in range(q):p[i*q+y]=nX+i*q+G.neg[y];p[nX+i*q+y]=i*q+G.neg[y]
        P.append(p)
    for p in P:assert sorted(p)==list(range(n))
    seed=[(i*q+A[M[m][x]][b],nX+j*q+b) for i,x in enumerate(X) for j,m in enumerate(S) for b in range(q)]
    # c-shear check: point y->mu*y+c*x+d, x->lx ; line m->(mu m + c)/l
    es=set(seed)
    for p in P:
        for u,v in random.sample(seed,min(30,len(seed))):
            a_,b_=p[u],p[v];assert (min(a_,b_),max(a_,b_)) in es
    return n,P,seed,f"q{q}a{len(X)}b{len(S)}e{len(E)}g{len(gens)}{'D' if dual else ''}"
lock=threading.Lock();best={}
for f in os.listdir("pool"):
    p=f.split("_");best[int(p[0])]=max(best.get(int(p[0]),0),int(p[1]))
t0=time.time();lf={}
def job(k):
    if time.time()-t0>total:return
    n=random.randint(lo,hi);q=random.choice(qs)
    if not(1.1*q*q<n<2.05*q*q+6):return
    try:z=make(q,n)
    except AssertionError as e:print("ASSERT",q,n,flush=True);raise
    if not z:return
    n,P,seed,tag=z;b=f"tmp/{os.getpid()}_{k}"
    open(b+".p","w").write(str(len(P))+"\n"+"\n".join(" ".join(map(str,p)) for p in P));open(b+".e","w").write("".join(f"{u} {v}\n" for u,v in seed))
    s=random.randrange(10**8);frz=random.random()<FP;T=random.choice(["1","0.5","0.3","0.15"]);tag+="F" if frz else ""
    o=subprocess.run(["./symF",str(n),"P",b+".p","0",str(s),"4",T,"0.05","tmp",b+".e",tag]+(["F"] if frz else []),capture_output=True,text=True).stdout.split()
    os.remove(b+".p");os.remove(b+".e")
    if len(o)<2:return
    e=int(o[1]);fn=f"tmp/{n}_{e}_mPr1f0-{tag}s{s}.txt"
    with lock:
        l=lf.setdefault(n//4,[]);l.append(e-R.get(n,0));l.sort();good=len(l)<4 or e-R.get(n,0)>=l[int(len(l)*.75)]
    print("T",n,e-R.get(n,0),tag,T,flush=True)
    if not good:os.remove(fn);return
    o=subprocess.run(["./ref",fn,str(n),str(n),str(s),str(PT),"0.001","pool"],capture_output=True,text=True).stdout.split();os.remove(fn)
    e2=int(o[1]);print("P",n,e2-R.get(n,0),tag,T,flush=True);f2=f"pool/{n}_{e2}_ref{s}.txt"
    with lock:
        if e2>best.get(n,0):best[n]=e2;check(f2,n,e2);print(f"{int(time.time()-t0)}s n={n} sym={e} ref={e2} ({e2-R.get(n,0):+d}) {tag} T={T}",flush=True)
        elif e2<best[n]-2:os.remove(f2)
def go(k):
    try:job(k)
    except Exception as ex:print("ERR",repr(ex),flush=True)
with ThreadPoolExecutor(W) as ex:list(ex.map(go,range(int(total*W))))
