from bound_test import *
import time
from collections import Counter,defaultdict
seed=int(sys.argv[1]); T=float(sys.argv[2]); random.seed(seed)
N=0;bc=0;st=defaultdict(int);eq={};tot=Counter();ex={}
groups=0;t0=time.time()
while time.time()-t0<T:
    n=random.randint(3,6); mode=random.choice(['univ','ra','mix','mix2'])
    pool={'univ':[0],'ra':[0,0,2],'mix':[2,3,4,6,0],'mix2':[2,3,3,0]}[mode]
    m={(i,j):random.choice(pool) for i in range(n) for j in range(i+1,n)}
    O=Order(Cox(n,m)); groups+=1
    for _ in range(6):
        l=random.randint(4,10)
        X=O.G.e; w=[]
        for _ in range(60):
            if len(w)==l: break
            i=random.randrange(n)
            if not O.G.desc(X,i): X=O.G.rmul(X,i); w.append(i)
        if len(w)<4: continue
        J=[u for u in O.ideal(X)]; [O.ideal(u) for u in J]
        us=[u for u in J if 3<=O.L[X]-O.L[u]<=8]
        for U in random.sample(us,min(12,len(us))):
            c,r,a,b,e=compare(O,U,X); d=O.L[X]-O.L[U]-1;k=O.L[U]
            N+=1; tot[d,k]+=1; bc+=bool(a)
            if a: print('CYCLIC BOUND VIOLATED',m,w,U)
            if b:
                st[d,k]+=1; ex.setdefault((d,k),(n,{q:v for q,v in m.items()},w))
            if e and k>=1 and d>=4 and (d,k) not in eq: eq[d,k]=(m,w,O.L[U],r)
print('seed',seed,'groups',groups,'intervals',N,'violate cyclic',bc)
print('violate stacked by (d,k):',dict(sorted(st.items())))
print('smallest k=1 violations',{q:v for q,v in ex.items() if q[1]==1})
print('equality with cyclic at d>=4,k>=1:',eq)
