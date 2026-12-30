import sys,time
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
def cons(b,n):
    S=set()
    for u in range(1,n//b+1):
        for z in range(1,(n+u)//b+1):
            y=b*z-u
            if 1<=y<=n and z<=n: S.add(tuple(sorted({b*u,y,z})))
    return S
def val(b,v):
    k=0
    while v%b==0: v//=b;k+=1
    return k
def mincover(b,n):
    w=WCNF()
    for c in cons(b,n): w.append(list(c))
    for v in range(1,n+1): w.append([-v],weight=1)
    with RC2(w) as r: m=r.compute(); return r.cost,[v for v in m if v>0]
if __name__=="__main__":
    for b in map(int,sys.argv[2:]):
        t=time.time(); n=b
        while time.time()-t<float(sys.argv[1]):
            e=sum(1 for v in range(1,n+1) if val(b,v)%3)
            c,m=mincover(b,n)
            if c!=e: print('CE b',b,'n',n,'conj cover',e,'found',c,m); break
            n+=1
        print(b,'ok to',n-1,flush=True)
