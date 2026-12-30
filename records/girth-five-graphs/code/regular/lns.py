# lns.py file n k secs seed size : remove a region's inner edges and rebuild with CP-SAT; accept equal or better
import sys,random,time
from ortools.sat.python import cp_model
f,n,k,secs,seed,size=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6])
random.seed(seed);A=[set() for _ in range(n)]
for l in open(f):a,b=map(int,l.split());A[a].add(b);A[b].add(a)
def side():
    best=-1
    for t in range(30):
        s=[random.random()<.5 for _ in range(n)];ch=True
        while ch:
            ch=False
            for v in range(n):
                if sum(s[u]==s[v] for u in A[v])*2>len(A[v]):s[v]=not s[v];ch=True
        c=sum(s[u]!=s[v] for u in range(n) for v in A[u])
        if c>best:best=c;S=s[:]
    return S
def err():return sum(abs(k-len(x)) for x in A)
S=side();t0=time.time();it=0;cur=err();print("start",cur,flush=True)
while time.time()-t0<secs and cur>0:
    it+=1;bad=[v for v in range(n) if len(A[v])!=k];W=set(bad) if random.random()<.8 else {random.choice(bad)}
    B0=random.random()<.65;sz=random.randint(size//3,size)if not B0 else random.randint(size//4,size//2)
    # grow W along inner edges, sometimes jump over a plane edge
    while len(W)<sz:
        v=random.choice(tuple(W));r=random.random()
        I=[u for u in A[v] if S[u]==S[v] and u not in W]
        if r<.75 and I:W.add(random.choice(I))
        elif r<.9:W.add(random.choice(tuple(A[v])))
        else:W.add(random.randrange(n))
    rem=[(u,v) for u in W for v in A[u] if S[u]==S[v] and (u<v or v not in W)]
    rem+=[(v,u) for v in bad for u in A[v] if S[u]!=S[v] and random.random()<.3]
    if B0:
        X=random.sample(sorted(W),min(len(W),random.randint(1,4)))
        rem+=[(u,v) for u in X for v in A[u]]
    rem=list({(min(e),max(e)) for e in rem})
    for u,v in rem:A[u].discard(v);A[v].discard(u)
    need=[k-len(A[v]) for v in range(n)];D=[v for v in range(n) if need[v]>0]
    N2=[set().union(*(A[x] for x in A[v]))|A[v]|{v} if A[v] else {v} for v in range(n)]
    N3={v:set().union(*(N2[x] for x in A[v]))|N2[v] if A[v] else {v} for v in D}
    C=[(u,v) for i,u in enumerate(D) for v in D[i+1:] if v not in N3[u]]
    m=cp_model.CpModel();x={e:m.NewBoolVar("") for e in C};inc={v:[] for v in D}
    for e in C:inc[e[0]].append(e);inc[e[1]].append(e)
    Cs=set(C)
    for v in D:
        if need[v]>0:m.Add(sum(x[e] for e in inc[v])<=need[v])
        L=[(e[0]+e[1]-v) for e in inc[v]]
        for i,b in enumerate(L):
            for c in L[i+1:]:
                if c in N2[b]:m.AddBoolOr([x[(min(v,b),max(v,b))].Not(),x[(min(v,c),max(v,c))].Not()])
    for a,b in C:
        for p in A[a]:
            for q in A[b]:
                g=(min(p,q),max(p,q))
                if g in Cs and (a,b)<g:m.AddBoolOr([x[(a,b)].Not(),x[g].Not()])
    old=[e for e in rem]
    for e in C:m.AddHint(x[e],e in rem)
    # randomised tie-break
    m.Maximize(sum((1000+random.randrange(3))*x[e] for e in C))
    tl=time.time();ok=False
    while time.time()-tl<12:
        s=cp_model.CpSolver();s.parameters.max_time_in_seconds=5;s.parameters.num_workers=1;s.parameters.random_seed=random.randrange(10**6)
        r=s.Solve(m)
        if r not in(cp_model.OPTIMAL,cp_model.FEASIBLE):break
        ch=[e for e in C if s.Value(x[e])];B=[set(z) for z in A]
        for a,b in ch:B[a].add(b);B[b].add(a)
        cuts=set()
        for a,b in ch:
            for p in B[a]:
                if p==b:continue
                if p in B[b]:cuts.add(frozenset([(min(e),max(e)) for e in((a,b),(a,p),(p,b))]))
                for q in B[p]:
                    if q!=a and q!=b and q in B[b]:cuts.add(frozenset([(min(e),max(e)) for e in((a,b),(a,p),(p,q),(q,b))]))
        if not cuts:ok=True;break
        for c in cuts:m.AddBoolOr([x[e].Not() for e in c if e in x])
    acc=False
    if ok:
        new=sum(abs(k-len(z)) for z in B)
        if new<=cur:A=B;acc=True;
        if new<cur:cur=new;print("improved",cur,"at",it,flush=True)
    if not acc:
        for u,v in rem:A[u].add(v);A[v].add(u)
    if it<4 or it%20==0:print(it,"removed",len(rem),"cand",len(C),"B" if B0 else "A","acc",acc,"new",new if ok else None,round(time.time()-tl,1),flush=True)
name=f"rg/{'REG' if cur==0 else 'X'}_{n}_{k}_{cur}_L{seed}.txt"
open(name,"w").write("".join(f"{u} {v}\n" for u in range(n) for v in A[u] if u<v));print(name,"iterations",it)
