import sys,time
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from heg import cons,val
def maxpack(b,n):
    U=[v for v in range(1,n+1) if val(b,v)<=2]; Us=set(U)
    C=[c for c in cons(b,n) if all(v in Us for v in c)]
    w=WCNF(); pool=IDPool(start_from=len(C)+1)
    by={}
    for i,c in enumerate(C):
        for v in c: by.setdefault(v,[]).append(i+1)
    for v,l in by.items():
        if len(l)>1:
            e=CardEnc.atmost(l,bound=1,vpool=pool,encoding=EncType.seqcounter); 
            for cl in e.clauses: w.append(cl)
    for i in range(len(C)): w.append([i+1],weight=1)
    with RC2(w) as r:
        m=r.compute(); chosen=[C[i] for i in range(len(C)) if m[i]>0]
    return len(chosen),chosen,len(U)-(n-n//b)
for b in map(int,sys.argv[2:]):
    t=time.time(); bad=[]
    for n in range(b,int(sys.argv[1])+1):
        k,ch,need=maxpack(b,n)
        if k<need: bad.append((n,k,need))
        if time.time()-t>35: break
    print('b',b,'n<=',n,'packing short at',bad[:8],len(bad),round(time.time()-t,1),flush=True)
