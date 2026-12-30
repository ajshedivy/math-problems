"""Exact checks for PROOF_MS.md. Independent of the search code. Arithmetic mod a large prime for ranks (rank mod p <= true rank is
irrelevant here: the proof works over any field with enough elements, so all identities are checked over F_p itself)."""
import random, itertools, sys
P = 1000003
def rank(rows):
    rows=[r[:] for r in rows]; rk=0
    if not rows: return 0
    for c in range(len(rows[0])):
        pv=next((i for i in range(rk,len(rows)) if rows[i][c]%P),None)
        if pv is None: continue
        rows[rk],rows[pv]=rows[pv],rows[rk]; inv=pow(rows[rk][c],P-2,P); rows[rk]=[x*inv%P for x in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]%P:
                f=rows[i][c]; rows[i]=[(x-f*y)%P for x,y in zip(rows[i],rows[rk])]
        rk+=1
    return rk
def hasK(A,n,p,q):            # p rows with q common columns
    return any(sum(all(A[i][j] for i in Q) for j in range(n))>=q for Q in itertools.combinations(range(n),p))
def T_(A): return [list(c) for c in zip(*A)]
def free(A,n,s,t): return not hasK(A,n,s,t) and not hasK(T_(A),n,s,t)
def saturated(A,n,s,t):
    if not free(A,n,s,t): return False
    for i in range(n):
        for j in range(n):
            if not A[i][j]:
                A[i][j]=1; f=free(A,n,s,t); A[i][j]=0
                if f: return False
    return True
def newcopy(A,n,i,j,s,t):     # does the non-edge ij create a K_{s,t} through ij?
    B=T_(A)
    for X,a,b in((A,i,j),(B,j,i)):
        c=[k for k in range(n) if k!=a and X[k][b]]
        for S in itertools.combinations(c,s-1):
            if sum(X[a][y] and all(X[k][y] for k in S) for y in range(n) if y!=b)>=t-1: return True
    return False
def nc_saturated(A,n,s,t): return all(A[i][j] or newcopy(A,n,i,j,s,t) for i in range(n) for j in range(n))
def randnc(n,s,t,rng):        # remove edges from K_{n,n} while the wider definition of saturation still holds
    A=[[1]*n for _ in range(n)]; cells=[(i,j) for i in range(n) for j in range(n)]; rng.shuffle(cells)
    for i,j in cells:
        A[i][j]=0
        if not nc_saturated(A,n,s,t): A[i][j]=1
    return A
def randsat(n,s,t,rng):
    A=[[0]*n for _ in range(n)]; cells=[(i,j) for i in range(n) for j in range(n)]; rng.shuffle(cells)
    hubs=rng.randrange(0,t)
    cells.sort(key=lambda c: 0 if (c[0]<hubs and rng.random()<.9) or (c[1]<hubs and rng.random()<.9) else 1)
    for i,j in cells:
        A[i][j]=1
        if not free(A,n,s,t): A[i][j]=0
    return A
def zvecs(A,n,s,t):           # relations z_Q for tight Q among ROWS; g_u=(1,u,..,u^(s-2)), Lagrange-type coefficients 1/prod(x_i-x_j)
    Z=[]
    for Q in itertools.combinations(range(n),s):
        if sum(all(A[i][j] for i in Q) for j in range(n))>=t-1:
            z=[0]*n
            for i in Q:
                d=1
                for k in Q:
                    if k!=i: d=d*(i-k)%P
                z[i]=pow(d,P-2,P)
            for e in range(s-1): assert sum(z[i]*pow(i,e,P) for i in Q)%P==0
            Z.append(z)
    return Z
def quotient(Z,n):            # vectors a_u of R^n/Z: columns of a basis of the annihilator of Z
    rows=[z[:] for z in Z]; piv=[]; rk=0
    for c in range(n):
        pv=next((i for i in range(rk,len(rows)) if rows[i][c]%P),None)
        if pv is None: continue
        rows[rk],rows[pv]=rows[pv],rows[rk]; inv=pow(rows[rk][c],P-2,P); rows[rk]=[x*inv%P for x in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]%P:
                f=rows[i][c]; rows[i]=[(x-f*y)%P for x,y in zip(rows[i],rows[rk])]
        piv.append(c); rk+=1
    fr=[c for c in range(n) if c not in piv]
    ann=[]
    for f in fr:
        w=[0]*n; w[f]=1
        for i,c in enumerate(piv): w[c]=-rows[i][f]%P
        ann.append(w)
    return [[w[u] for w in ann] for u in range(n)], len(fr)
def check(A,n,s,t):
    B=T_(A); a,r=quotient(zvecs(A,n,s,t),n); b,rr=quotient(zvecs(B,n,s,t),n); e=sum(map(sum,A)); m=s+t-2
    assert r>=s-1 and rr>=s-1
    for X,k in((a,r),(b,rr)):
        for Q in itertools.combinations(range(n),s-1): assert rank([X[u] for u in Q])==s-1 if s>1 else True
    dA=sum(rank([a[u] for u in range(n) if A[u][v]]) if r else 0 for v in range(n))
    dB=sum(rank([b[v] for v in range(n) if A[u][v]]) if rr else 0 for u in range(n))
    assert e>=(t-1)*(n-r)+dA and e>=(t-1)*(n-rr)+dB
    assert dA>=r*rr+(s-1)*(n-rr) and dB>=r*rr+(s-1)*(n-r)
    if r and rr: assert rank([[x*y%P for x in a[u] for y in b[v]] for u in range(n) for v in range(n) if A[u][v]])==r*rr
    assert e>=m*n-m*m//4
    return e-(m*n-m*m//4),r,rr
def construction(n,s,t):
    m=s+t-2; v=m//2; A=[[0]*n for _ in range(n)]
    for i in range(v):
        for j in range(v): A[i][j]=1
    for i in range(n-v):
        for d in range(t-s): A[v+i][v+(i+d)%(n-v)]=1
        for k in range(s-1): A[v+i][k]=1; A[k][v+i]=1
    return A
if __name__=='__main__':
    for t in range(1,7):
        for s in range(1,t+1):
            n0=max(t,(3*t-s)//2-1)
            for n in range(n0,n0+3):
                if n>10: continue
                A=construction(n,s,t); assert saturated(A,n,s,t),(n,s,t); assert check(A,n,s,t)[0]==0
    print('construction ok (saturated, attains the bound), t<=6')
    rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1); cnt=0; nf=0; mn={}
    for rep in range(int(sys.argv[2]) if len(sys.argv)>2 else 40):
        for s,t,n in((1,3,7),(2,2,7),(2,3,7),(2,4,8),(2,5,8),(3,3,7),(3,4,7),(3,5,8),(4,5,8),(4,4,7),(2,6,9)):
            A=randsat(n,s,t,rng); assert nc_saturated(A,n,s,t); d=check(A,n,s,t); cnt+=1; mn[s,t,n]=min(mn.get((s,t,n),(99,)),d)
            A=randnc(n,s,t,rng); nf+=not free(A,n,s,t); d=check(A,n,s,t); cnt+=1; mn[s,t,n]=min(mn[s,t,n],d)
    print(cnt,'random saturated graphs,',nf,'of them containing K_{s,t}: all steps hold; smallest excess (excess,r,r\'):',mn)
