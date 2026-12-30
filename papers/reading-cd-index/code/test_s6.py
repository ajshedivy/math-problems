from bound_test import *
import time
from collections import defaultdict
s=int(sys.argv[1]); random.seed(s); n=6
O=Order(Cox(n-1,{(i,i+1):3 for i in range(n-2)})); w0=O.G.e; ch=True
while ch:
    ch=False
    for i in range(n-1):
        if not O.G.desc(w0,i): w0=O.G.rmul(w0,i); ch=True
els=list(O.ideal(w0)); [O.ideal(x) for x in els]
# all intervals with d<=6 (split over 4 processes), plus d=7,8,9 sampled
N=defaultdict(int);bc=0;bs=defaultdict(int)
els.sort(key=lambda x:(O.L[x],x))
for a,V in enumerate(els):
    if a%4!=s: continue
    for U in O.ideal(V):
        d=O.L[V]-O.L[U]-1
        if 2<=d<=6 or (7<=d<=9 and random.random()<[.15,.05,.015][d-7]):
            _,_,x,y,e=compare(O,U,V); N[d]+=1; bc+=bool(x)
            if y: bs[d,O.L[U]]+=1
            if e and O.L[U] and d>3: print('EQ',d)
print('S6 part',s,'intervals by d',dict(N),'violate cyclic',bc,'violate stacked',dict(bs))
