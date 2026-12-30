import sys, itertools
from crt import *
p=int(sys.argv[1]); ns=[int(x) for x in sys.argv[2].split(',')]
def irreducibles(d):
    out=[]
    for c in itertools.product(range(p),repeat=d):
        m=list(c)+[1]
        if all(pmod(m,list(q)+[1],p)!=[0]*e for e in range(1,d//2+1) for q in itertools.product(range(p),repeat=e)) : out.append(m)
    return out
def power(m,e):
    r=[1]
    for _ in range(e): r=pmul(r,m,p)
    return r
# candidate families: each "place" can be used with one exponent
places=[('inf',None)]+[('poly',[(-a)%p,1]) for a in range(p)]+[('poly',q) for d in ((2,3,4) if p==2 else (2,3)) for q in irreducibles(d)]
maxdeg=2*max(ns)-1
cands=[]  # per place: list of (deg, cost, mod)
known={}  # cost guesses = target for flip piece search
for kind,q in places:
    opts=[]
    for e in range(1,6 if p==2 else 5):
        if kind=='inf': mod=('inf',e); deg=e
        else:
            deg=(len(q)-1)*e
            if deg>8: break
            mod=('poly',power(q,e))
        if deg>8: break
        d,T=piece_tensor(mod,p)
        terms=get_piece(mod,p,1,secs=8 if deg<=4 else 20)
        opts.append((deg,len(terms),mod))
    cands.append(opts); print(kind,q,[(o[0],o[1]) for o in opts],flush=True)
for n in ns:
    N2=2*n-1
    # knapsack DP over places: exact degree N2
    dp={0:(0,[])}
    for opts in cands:
        nd=dict(dp)
        for deg0,(c0,ch) in dp.items():
            for deg,cost,mod in opts:
                D=deg0+deg
                if D<=N2 and (D not in nd or nd[D][0]>c0+cost): nd[D]=(c0+cost,ch+[(mod,cost)])
        dp=nd
    cost,ch=dp[N2]; print("n",n,"CRT rank",cost,[(m[0],m[1],c) for m,c in ch],flush=True)
    terms=build(p,n,[m for m,c in ch],[c for m,c in ch]); write(p,n,terms,f"crt/f{p}p{n}")
