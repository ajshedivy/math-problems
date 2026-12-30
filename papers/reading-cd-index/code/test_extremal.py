from bound_test import *
import time
from collections import defaultdict
# near-extremal intervals: spread-out words v, and only those u for which the level l-2 is largest
seed=int(sys.argv[1]); T=float(sys.argv[2]); random.seed(seed)
N=bc=0; st=defaultdict(int); tot=defaultdict(int); ex={}; groups=0; t0=time.time()
while time.time()-t0<T:
    n=random.randint(3,6); l=random.randint(6,11)
    pool=random.choice([[0],[0,0,0,2],[0,0,2],[3,0,2],[2,3,3],[2,3,4,6,0]])
    m={(i,j):random.choice(pool) for i in range(n) for j in range(i+1,n)}
    O=Order(Cox(n,m)); groups+=1
    X=O.G.e; w=[]
    for _ in range(80):
        if len(w)==l: break
        c=[i for i in range(n) if not O.G.desc(X,i)]
        c=[i for i in c if i not in w[-2:]] or c
        if not c: break
        i=random.choice(c); X=O.G.rmul(X,i); w.append(i)
    l=len(w)
    if l<6: continue
    J=O.ideal(X); [O.ideal(u) for u in J]
    lv2=[x for x in J if O.L[x]==l-2]
    for d in range(4,8):
        k=l-d-1
        if k<1: continue
        cand=[u for u in J if O.L[u]==k]
        if not cand: continue
        cnt={u:sum(u in O.ideal(x) for x in lv2) for u in cand}
        best=sorted(cand,key=lambda u:-cnt[u])[:3]
        for U in best:
            c,r,a,b,e=compare(O,U,X); N+=1; tot[d,k]+=1; bc+=bool(a)
            if a: print('CYCLIC BOUND VIOLATED',m,w)
            if e: print('EQUALITY',m,w,d,k)
            if b:
                st[d,k]+=1
                uw=[];Y=U
                while Y!=O.G.e:
                    i=next(i for i in range(n) if O.G.desc(Y,i)); uw.insert(0,i); Y=O.G.rmul(Y,i)
                ex.setdefault((d,k),(n,{q:v for q,v in m.items()},w,uw,b))
print('seed',seed,'groups',groups,'intervals',N,'violate cyclic',bc)
print('tested by (d,k):',dict(sorted(tot.items())))
print('violate stacked by (d,k):',dict(sorted(st.items())))
for q in sorted(ex): print(' ',q,ex[q])
