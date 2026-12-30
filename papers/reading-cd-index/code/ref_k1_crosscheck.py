# cross-check of k1.cpp against the matrix program (bound_test.py): random groups, k=1, s occurring >=3 times, >=3 others
import sys,random,time
from bound_test import *
random.seed(5); mx={4:{},5:{},6:{}}; N={4:0,5:0,6:0}; t0=time.time()
while time.time()-t0<100:
    d=random.choice((4,5,6)); l=d+2; n=random.randint(3,5); pool=random.choice([[0],[2,3,3],[0,0,2],[2,3,4,6,0],[2,2,3]])
    O=Order(Cox(n,{(i,j):random.choice(pool) for i in range(n) for j in range(i+1,n)})); X=O.G.e; w=[]
    for _ in range(50):
        if len(w)==l: break
        c=[i for i in range(n) if not O.G.desc(X,i)]
        if not c: break
        i=0 if 0 in c and random.random()<.6 else random.choice(c); X=O.G.rmul(X,i); w.append(i)
    if len(w)<l or w.count(0)<3 or l-w.count(0)<3: continue
    c,r,a,b,e=compare(O,O.word([0]),X); assert not b and not a; N[d]+=1
    for q in c: mx[d][q]=max(mx[d].get(q,0),c[q])
print(N,mx)
