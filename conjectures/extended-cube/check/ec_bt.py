# solver-free exact count for n<=3: branch over vertices
import itertools
for n in (1,2,3):
    V=[v for v in itertools.product((0,1,2),repeat=n) if any(c!=2 for c in v)]
    d=lambda u,v:sum(1 for a,b in zip(u,v) if a!=2 and b!=2 and a!=b)
    nb=[sum(1<<j for j in range(len(V)) if d(V[i],V[j])==1) for i in range(len(V))]
    best=[0,0]
    def go(P,k):
        if k+bin(P).count('1')<best[0]: return
        if not P:
            if k>best[0]: best[:]=[k,0]
            best[1]+= k==best[0]; return
        i=P.bit_length()-1; Q=P&~(1<<i)
        go(Q&~nb[i],k+1)
        if nb[i]&P: go(Q,k)
    go((1<<len(V))-1,0); print(n,best)
