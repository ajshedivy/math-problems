from bound_test import *
import time
from collections import Counter
L=lambda s:[int(x) for x in s]
m=univ(5); m[0,1]=2
O=Order(Cox(5,m)); print(compare(O,O.word(L('01')),O.word(L('0123401')))); print('stacked',stacked(4,7)); print('cyclic',cyclic(4,7))
O=Order(Cox(4,univ(4))); print(compare(O,O.word([0]),O.word(L('012301230')))[1:])
O=Order(Cox(3,univ(3))); print('graham',compare(O,O.word(L('1201')),O.word(L('1201201201')))[:4])
# exhaustive small symmetric groups
for n in (3,4,5):
    O=Order(Cox(n-1,{(i,i+1):3 for i in range(n-2)}))
    w0=O.G.e
    ch=True
    while ch:
        ch=False
        for i in range(n-1):
            if not O.G.desc(w0,i): w0=O.G.rmul(w0,i); ch=True
    els=list(O.ideal(w0)); [O.ideal(x) for x in els]
    N=0;bc=0;bs=0;eq=Counter();t=time.time()
    for V in els:
        for U in O.ideal(V):
            if O.L[V]-O.L[U]>=3:
                _,_,a,b,e=compare(O,U,V); N+=1; bc+=bool(a); bs+=bool(b)
                if e: eq[O.L[V]-O.L[U]-1,O.L[U]]+=1
    print('S',n,'group order',len(els),'intervals',N,'violate cyclic',bc,'violate stacked',bs,'equality (d,k):',dict(eq),round(time.time()-t))
print('graham, dual stacked',stacked(5,10))
