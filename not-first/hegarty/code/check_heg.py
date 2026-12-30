"""Exact checks for HEGARTY.md.  python3 check_heg.py ineq QMAX b...   /  python3 check_heg.py brute b n trials
ineq: every numerical claim of the proof, all parameters q<=QMAX.
brute: the combinatorial claims (|T|-|S1|-|Q| >= 0, and Z-case extras) on random maximal solution-free sets."""
import sys, random
def ineq(b,QM):
    f=lambda x: x-x//b if x>0 else 0
    cnt=[0]*5
    for q in range(1,QM+1):
     for t in range(b):
      m=b*q+t
      for r in range(b):
       n=b*m+r
       for Z in range(0,m+1):
        if Z and Z%b==0: continue
        if Z>q and b*Z-m>(b+1)*q:             # Case 1
            assert (b+1)*q<=n and b*Z<=n+0; cnt[0]+=1; continue
        for zp in list(range(m+1,min(n,m+2*q+2*b)+1))+[n+1]:
            if zp<=n and zp%b==0: continue
            d=zp-m; C=min(b*zp-n-1,m)
            assert C>=0
            w=min(Z,C//(b-1))
            D=f(zp-1)-f(Z)+f(w)-f(C)-f(q)
            if Z<=q or w==Z:                   # Case 2
                E1=1 if C>=2*b-1 else 0
                if q==1 and t==0 and d==1: E1=1   # then b+1=z' in S, so Q is empty
                assert D+E1>=0,(b,q,t,r,Z,zp); cnt[1]+=1
            else:                               # Case 3
                assert Z>=q+1 and C+1<=(b-1)*Z
                assert b*zp-m>=b*Z and b*zp-m>zp
                h=max(0,b*Z-zp); c=C+1
                I1=[u for u in range(max(c,h+1),(b-1)*Z) if u%b]
                I2=[z for z in range(1,Z) if z%b and h<(b-1)*z<c]
                assert len(I1)+len(I2)>=f(q),(b,q,t,r,Z,zp); cnt[2]+=1
    print('b',b,'q<=',QM,'cases checked',cnt[:3],flush=True)
def val(b,v):
    k=0
    while v%b==0: v//=b;k+=1
    return k
def free_add(S,v,b,n):
    """can v be added to S keeping it free of x+by=b^2 z"""
    A=S|{v}
    for y in A:
        x=b*b*v-b*y
        if x in A: return False
        k=v+b*y                      # v as x
        if k%(b*b)==0 and k//(b*b) in A: return False
        k=y+b*v                      # v as y, y as x
        if k%(b*b)==0 and k//(b*b) in A: return False
        x=b*b*y-b*v                  # v as y, y as z
        if x in A: return False
    return True
def brute(b,n,trials):
    f=lambda x: x-x//b
    m=n//b; q=m//b; U=[v for v in range(1,n+1) if val(b,v)<=2]
    best=0; seen=[0,0,0]
    for _ in range(trials):
        w0=random.choice([0.2,1,1,3]); thr=random.choice([0,q,m,m+q,random.randrange(n)])
        order=sorted(U,key=lambda v: random.random()*(w0 if v%b else 1)*(3 if (v%b and v<=thr) else 1))
        S=set()
        for v in order:
            if free_add(S,v,b,n): S.add(v)
        N0=[v for v in range(1,n+1) if v%b]
        S1={v for v in N0 if b*v in S}; Q={v for v in N0 if b*b*v in S}; T={v for v in N0 if v not in S}
        assert len(T)>=len(S1)+len(Q); best=max(best,len(S))
        if not Q: pass
        Z=max([v for v in N0 if v<=m and v in S],default=0); zp=min([v for v in N0 if v>m and v in S],default=n+1)
        if Z>q and b*Z-m>(b+1)*q:
            I=[b*Z-u for u in S1]+[(b+1)*s for s in Q]; assert len(set(I))==len(I) and set(I)<=T; seen[0]+=1; continue
        C=min(b*zp-n-1,m); w=min(Z,C//(b-1))
        if Z<=q or w==Z:
            D=f(zp-1)-f(Z)+f(w)-f(C); assert len(T)-len(S1)>=D; seen[1]+=1
        else:
            h=max(0,b*Z-zp); c=C+1
            J=[]
            for u in S1:
                if u<=h or u<(b-1)*Z: J.append(b*Z-u)
                else: J.append(b*zp-u)
            for u in range(1,(b-1)*Z):
                if u%b==0 or u<=h: continue
                if u>=c: J.append(b*zp-u if u in S1 else b*Z-u)
                elif u%(b-1)==0: J.append(u//(b-1) if u in S1 else b*Z-u)
            assert len(set(J))==len(J) and set(J)<=T,(b,n,sorted(S)); assert len(J)-len(S1)>=f(q); seen[2]+=1
    print('b',b,'n',n,'best',best,'bound',n-n//b,'cases',seen,flush=True)
if sys.argv[1]=='ineq':
    for b in map(int,sys.argv[3:]): ineq(b,int(sys.argv[2]))
else: brute(int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
