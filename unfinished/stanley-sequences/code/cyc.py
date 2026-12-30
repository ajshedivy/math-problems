import sys,itertools,time
from sympy import primitive_root,isprime
from pysat.solvers import Cadical153
def order_for(p,C,N):
    C=sorted(C); idx={c:i for i,c in enumerate(C)}; n=len(C); s=set(C)
    # p-free cyclic incl degenerate
    for a in C:
        for d in range(1,N):
            if all((a+i*d)%N in s for i in range(p)): return 'notfree'
    nv=0;P={}
    for i in range(n):
        for j in range(n):
            if i!=j: nv+=1;P[i,j]=nv
    cl=[]
    for i in range(n):
        for j in range(i+1,n): cl.append([P[i,j],P[j,i]]);cl.append([-P[i,j],-P[j,i]])
        for j in range(n):
            for k in range(n):
                if len({i,j,k})==3: cl.append([-P[i,j],-P[j,k],P[i,k]])
    for x in range(N):
        if x in s: continue
        cv=[]
        for d in range(1,N):
            ap=[(x-(p-1-i)*d)%N for i in range(p-1)]
            if all(y in s for y in ap) and len(set(ap))==p-1:
                nv+=1;cv.append(nv)
                for i in range(p-2): cl.append([-nv,P[idx[ap[i]],idx[ap[i+1]]]])
        if not cv: return 'nocover'
        cl.append(cv)
    with Cadical153(bootstrap_with=cl) as S:
        if not S.solve(): return 'noorder'
        m=set(l for l in S.get_model() if l>0)
        rank=sorted(range(n),key=lambda i:sum(1 for j in range(n) if j!=i and P[j,i] in m))
        L=[];prev=-1
        for i in rank:
            c=C[i]; r=c
            while r<=prev: r+=N
            L.append(r);prev=r
        L=[x-L[0] for x in L]
        return L
if __name__=="__main__":
    p=int(sys.argv[1]);qmax=int(sys.argv[2]);E=eval(sys.argv[3])
    stat={}
    for q in range(p+1,qmax):
        if not isprime(q): continue
        g=primitive_root(q);lg={}
        y=1
        for i in range(q-1): lg[y]=i;y=y*g%q
        for e in E:
            if (q-1)%e: continue
            for r in range(1,e):
                for cls in itertools.combinations(range(1,e),r-1):
                    cls=(0,)+cls
                    for z in (0,1):
                        base=[x for x in range(1,q) if lg[x]%e in cls]+([0] if z else [])
                        # translate so that some element is 0
                        trans=[0] if z else [base[0]]
                        for tt in trans:
                            C=sorted((x-tt)%q for x in base)
                            res=order_for(p,C,q)
                            stat[res if isinstance(res,str) else 'OK']=stat.get(res if isinstance(res,str) else 'OK',0)+1
                            if not isinstance(res,str): print('FOUND',q,e,cls,z,len(C),res,flush=True)
        print(q,stat,flush=True)
