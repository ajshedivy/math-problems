# list prime connected (P5,diamond)-free graphs with a triangle and no triangle-vertex lying in just one maximal clique
import sys; sys.argv=['x','50',sys.argv[1]]; N=int(sys.argv[2])
src=open('enum_L.py').read().split("lev={cert")[0]; exec(src)
def prime(A,n):
    for i in range(n):
        for j in range(i):
            M=1<<i|1<<j; ch=True
            while ch:
                ch=False
                for v in range(n):
                    if not M>>v&1:
                        k=A[v]&M
                        if k and k!=M: M|=1<<v; ch=True
            if M!=(1<<n)-1: return False
    return True
lev={cert([6,5,3],3):(6,5,3)};n=3
while True:
    out=[]
    for A in lev.values():
        if not prime(A,n): continue
        cl=[cliques_in(A,A[v]) for v in range(n)]
        T=[v for v in range(n) if any(c&(c-1) for c in cl[v])]
        if any(len(cl[v])==1 for v in T): continue
        D=sum(bin(c).count('1')-1 for v in range(n) for c in cl[v] if c&(c-1) and (c&-c)>1<<v)
        out.append((D,T,[bits(a) for a in A],[len(c) for c in cl]))
    print(n,len(lev),len(out))
    for o in out: print("   D",o[0],"T",o[1],"m",o[3],"adj",o[2])
    sys.stdout.flush()
    if n==N: break
    new={}
    for A in lev.values():
        def rec(i,S):
            if i==n:
                if S and ok(A,S,n):
                    B=[A[j]|((S>>j&1)<<n) for j in range(n)]+[S]
                    c=cert(B,n+1)
                    if c not in new: new[c]=tuple(B)
                return
            rec(i+1,S)
            T=S|1<<i
            if cliques_in(A,T) is not None: rec(i+1,T)
        rec(0,0)
    lev=new;n+=1
