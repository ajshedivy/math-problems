import sys
from sympy import primitive_root, isprime
def runs_ok(p,N,s):
    # near-modular p-free cyclic: s list bool. returns True if ok
    # for each residue x not in s need d; for x in s none
    pass
def check(p,q,g,e,classes,zero,lg):
    # set = {x!=0: lg[x]%e in classes} U {0 if zero}; invariant under e-th powers
    ins=[False]*q
    for x in range(1,q): ins[x]=(lg[x]%e) in classes
    ins[0]=zero
    cov=[False]*q
    # AP with diff d ending at x: scale so d in reps g^i,i<e ; x any
    covcl=set(); 
    for i in range(e):
        d=pow(g,i,q); 
        run=0; x=0
        # run length of consecutive (step d) in-set ending before x
        r=0
        for k in range(2*q):
            y=(k*d)%q
            if k>=q or True:
                if r>=p-1 and k>=p:
                    if ins[y]: return False
                    covcl.add(-1 if y==0 else lg[y]%e)
            r=r+1 if ins[y] else 0
    need=set(range(e))-set(classes)
    if not zero: need.add(-1)
    return need<=covcl
import itertools
for p in [3,5,7,11,13,17,19,23]:
    f=[]
    for q in range(p+1,1500):
        if not isprime(q): continue
        g=primitive_root(q); lg=[0]*q; y=1
        for i in range(q-1): lg[y]=i; y=y*g%q
        for e in (2,3,4,5,6,8):
            if (q-1)%e: continue
            for r in range(1,e):
                for cl in itertools.combinations(range(1,e),r-1):
                    for z in (False,True):
                        if check(p,q,g,e,(0,)+cl,z,lg): f.append((q,e,(0,)+cl,z,r*(q-1)//e+z))
        if len(f)>6: break
    print(p,f[:7],flush=True)
