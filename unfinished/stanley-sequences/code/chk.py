import itertools
def nearmod(p,L,N):
    R=[l%N for l in L]
    if len(set(R))!=len(R) or 0 not in L: return 'dup/0'
    s=set(R)
    for a in s:
        for d in range(1,N):
            if all((a+i*d)%N in s for i in range(p)): return 'notfree'
    cov=set()
    for c in itertools.combinations(sorted(L),p-1):
        d=(c[1]-c[0])%N
        if all((c[i+1]-c[i]-d)%N==0 for i in range(p-2)): cov.add((c[-1]+d)%N)
    if cov&s: return 'covers element'
    if len(cov|s)!=N: return 'uncovered %s'%sorted(set(range(N))-cov-s)
    return True
def S0(p,k):
    out=[0]
    for i in range(k): out=[x+j*p**i for j in range(p-1) for x in out]
    return out
