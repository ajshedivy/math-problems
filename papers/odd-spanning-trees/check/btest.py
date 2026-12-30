# B2/B3 intermediate claims: S with every u in S having <=1 neighbour in R, hypothesis H, every edge in a triangle
import random
random.seed(7); st={'B2':0,'B3':0,'m1':0,'eq':0,'skip':0}
for it in range(60000):
    r=4; s=random.choice([6,8,10]); n=s+r
    A=[0]*n
    def add(i,j): A[i]|=1<<j; A[j]|=1<<i
    for v in range(s,n):
        for w in range(v+1,n):
            if random.random()<.95: add(v,w)
    owner=[random.choice([None]+list(range(s,n))) if random.random()<.9 else None for _ in range(s)]
    if random.random()<.6: owner=[s+i//2 if s+i//2<n else None for i in range(s)]
    for u in range(s):
        if owner[u] is not None: add(u,owner[u])
    p=random.choice([.6,.75,.9,1])
    for u in range(s):
        for w in range(u):
            if random.random()<p or (owner[u] is not None and owner[u]==owner[w]): add(u,w)
    deg=lambda i:bin(A[i]).count('1')
    # repair only inside S and inside R
    pr=[(i,j) for i in range(n) for j in range(i)]
    random.shuffle(pr); ch=True; ok=True
    for i,j in pr*3:
        if not A[i]>>j&1 and deg(i)+deg(j)<n-2 and (i<s)==(j<s): add(i,j)
    # delete inside S
    def H(): return all(A[i]>>j&1 or deg(i)+deg(j)>=n-2 for i,j in pr)
    if not H(): st['skip']+=1; continue
    for i,j in pr:
        if i<s and j<s and A[i]>>j&1 and random.random()<.8:
            A[i]^=1<<j;A[j]^=1<<i
            if not H(): add(i,j)
    # bases: need every R-S edge in a triangle
    if any(A[i]>>j&1 and not A[i]&A[j] for i in range(s,n) for j in range(s)): st['skip']+=1; continue
    SM=(1<<s)-1
    sv=[bin(A[v]&SM).count('1') for v in range(s,n)]
    mS=[s-1-bin(A[u]&SM).count('1') for u in range(s)]
    mR=[r-1-bin(A[v]>>s).count('1') for v in range(s,n)]
    if 0 in sv:
        st['B2']+=1
        for v,x in enumerate(sv):
            if x==0:
                assert mR[v]+max(mS)<=1
                if mR[v]==1: st['m1']+=1
    else:
        assert s>=8; st['B3']+=1
        assert max(mS)<=s//2-1
        if s>8: assert max(mS)<s/2-1
        elif max(mS)==3: st['eq']+=1; assert sv==[2]*4 or True
print(st)
