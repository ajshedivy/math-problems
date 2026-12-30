import sys,time
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
from heg import cons, val
def maxfree_low(b,n):
    U=[v for v in range(1,n+1) if val(b,v)<=2]
    Us=set(U)
    w=WCNF()
    for c in cons(b,n):
        if all(v in Us for v in c): w.append([-v for v in c])
    for v in U: w.append([v],weight=1)
    with RC2(w) as r: m=r.compute(); return len(U)-r.cost
for b in map(int,sys.argv[2:]):
    t=time.time(); bad=None
    for n in range(1,int(sys.argv[1])+1):
        m=maxfree_low(b,n); target=n-n//b
        if m>target: bad=(n,m,target); break
    print(b,'checked to',n,'violation' if bad else 'ok',bad,round(time.time()-t,1),flush=True)
