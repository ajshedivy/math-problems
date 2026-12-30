# independent: all prime (P5,diamond)-free connected graphs, n<=N, with a triangle; drop those with a triangle-vertex of m=1; LP
import subprocess,sys,itertools as I
from scipy.optimize import linprog
N=int(sys.argv[1])
def dec(s):
    n=ord(s[0])-63; b=[(ord(c)-63)>>k&1 for c in s[1:] for k in range(5,-1,-1)]
    A=[0]*n; t=0
    for j in range(n):
        for i in range(j):
            if b[t]: A[i]|=1<<j; A[j]|=1<<i
            t+=1
    return n,A
bits=lambda x:[i for i in range(x.bit_length()) if x>>i&1]
def ok(n,A): # diamond-free: every nbhd P3-free ; P5-free
    for v in range(n):
        for u in bits(A[v]):
            c=A[u]&A[v]
            for w in bits(c):
                if c&~A[w]&~(1<<w): return False
    for c in range(n):
        for b,d in I.combinations(bits(A[c]),2):
            if A[b]>>d&1: continue
            for a in bits(A[b]&~A[c]&~A[d]&~(1<<c)):
                if A[d]&~A[c]&~A[b]&~A[a]&~(1<<c)&~(1<<a): return False
    return True
def prime(n,A):
    for i,j in I.combinations(range(n),2):
        M=1<<i|1<<j
        while True:
            add=0
            for v in range(n):
                if not M>>v&1 and A[v]&M and (A[v]&M)!=M: add|=1<<v
            if not add: break
            M|=add
        if M!=(1<<n)-1: return False
    return True
def analyse(n,A,g):
    cl=[set(bits(A[v]&A[u]))|{u,v} for v in range(n) for u in bits(A[v]) if u>v]
    cl=[set(c) for c in {frozenset(c) for c in cl}]
    big=[c for c in cl if len(c)>=3]
    if not big: return None
    T=set().union(*big)
    m={v:sum(v in c for c in cl) for v in range(n)}
    if any(m[v]==1 for v in T): return "m1"
    # variables s_0..s_{n-1}, r ; m_v = #big cliques at v + sum of s_u over size-2 cliques {u,v}
    c=[0.]*(n+1); Aub=[];bub=[]; c[n]=n; const=0
    for v in range(n):
        row=[0.]*(n+1); k=0
        for q in cl:
            if v in q:
                if len(q)>=3: k+=1
                else:
                    u=next(iter(q-{v})); row[u]+=1; c[u]-=1
        const-=k; row[n]=-1; Aub.append(row); bub.append(-k)
    bd=[(1,1) if v in T else (1,None) for v in range(n)]+[(4,None)]
    R=linprog(c,A_ub=Aub,b_ub=bub,bounds=bd)
    dem=sum(len(q)-2 for q in big)
    if R.status==2: return (g,n,"infeasible",dem)
    return (g,n,R.status,round(R.fun+const,6) if R.status==0 else None,dem,sorted(map(len,cl),reverse=True),[round(x,2) for x in R.x] if R.status==0 else None)
tot=0
for n in range(4,N+1):
    p=subprocess.Popen(["nice","-n","5","./gen",str(n)] if False else ["nauty-geng","-cq",str(n)],stdout=subprocess.PIPE,text=True)
    np=nt=nm=0
    for s in p.stdout:
        s=s.strip(); k,A=dec(s)
        if not ok(k,A) or not prime(k,A): continue
        np+=1; R=analyse(k,A,s)
        if R is None: continue
        nt+=1
        if R=="m1": continue
        nm+=1; print(R,"OK" if R[2]=="infeasible" or (R[2]==0 and R[3]>R[4]+1e-6) else "*** FAIL",flush=True)
    print("n",n,"prime",np,"with triangle",nt,"surviving",nm,flush=True)
