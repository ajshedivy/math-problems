import random,sys,time
from itertools import combinations
from ortools.sat.python import cp_model
def graph(P):
    """adjacency via common lower covers"""
    n=len(P);by={}
    for x,e in enumerate(P):
        for z in e: by.setdefault(z,[]).append(x)
    adj=[set() for _ in range(n)]
    for S in by.values():
        for a,b in combinations(S,2): adj[a].add(b);adj[b].add(a)
    return adj,by
def cliques(P,maxsub=6):
    adj,by=graph(P);C=set()
    for S in by.values():
        s=len(S)
        if s<2: continue
        rng=range(2,s+1) if s<=maxsub else [2,s-1,s]
        for k in rng:
            for c in combinations(S,k): C.add(tuple(sorted(c)))
    # merged cliques: not inside a single up-set
    mer=set()
    def rec(c,cand):
        if len(c)>=3: mer.add(tuple(c))
        if len(mer)>4000: return
        for i,x in enumerate(cand):
            rec(c+[x],[y for y in cand[i+1:] if y in adj[x]])
    for x in range(len(P)):
        cand=sorted(y for y in adj[x] if y>x)
        # avoid blowup: only extend with vertices, prune star-subsets of huge stars
        if len(cand)<=14: rec([x],cand)
    return sorted(C|mer),adj
def nxt(P,r,rnd,p=None,tl=20,obj=True,minH=1):
    """choose P_{n+1} over P; if p given demand a mod p kernel vector h; returns list or None"""
    C,adj=cliques(P);n=len(P);m=cp_model.CpModel();y=[m.NewBoolVar('') for _ in C]
    ed={};pt=[[] for _ in range(n)]
    for i,c in enumerate(C):
        for a,b in combinations(c,2): ed.setdefault((a,b),[]).append(y[i])
        for a in c: pt[a].append(y[i])
    for a in range(n):
        for b in adj[a]:
            if a<b: m.AddExactlyOne(ed[a,b])
        m.Add(sum(pt[a])<=len(P[a])+r)
    if p:
        if p==2:
            h=[m.NewBoolVar('') for _ in range(n)];val=h
        else:
            h=[m.NewBoolVar('') for _ in range(n)];val=[m.NewIntVar(0,p-1,'') for _ in range(n)]
            for i in range(n): m.Add(val[i]>=1).OnlyEnforceIf(h[i]);m.Add(val[i]==0).OnlyEnforceIf(h[i].Not())
        m.AddBoolOr(h)
        for a in range(n): m.Add(sum(pt[a])==len(P[a])+r).OnlyEnforceIf(h[a])
        for i,c in enumerate(C):
            k=m.NewIntVar(0,len(c)*(p-1)//p,'');m.Add(sum(val[a] for a in c)==p*k).OnlyEnforceIf(y[i])
    elif obj:
        m.Maximize(sum(rnd.randint(0,9)*v*(1 if rnd.random()<.8 else 3) for v in y))
    s=cp_model.CpSolver();s.parameters.max_time_in_seconds=tl;s.parameters.num_workers=1;s.parameters.random_seed=rnd.randint(1,10**6)
    st=s.Solve(m)
    if st in(cp_model.OPTIMAL,cp_model.FEASIBLE):
        E=[c for i,c in enumerate(C) if s.Value(y[i])];out=list(E)
        for a in range(n): out+=[(a,)]*(len(P[a])+r-sum(a in c for c in E))
        return ('SAT',out,[s.Value(v) for v in val] if p else None)
    return (s.StatusName(st),None,None)
if __name__=='__main__':
    r=int(sys.argv[1]);top=int(sys.argv[2]);lim=float(sys.argv[3]);seed=int(sys.argv[4]);ps=[int(x) for x in sys.argv[5].split(',')];lo=int(sys.argv[6])
    rnd=random.Random(seed);T=time.time();cnt={}
    while time.time()-T<lim:
        Ls=[[()],[(0,)]*r]
        while len(Ls)<=top:
            k=len(Ls)-1
            if k>=lo:
                for p in ps:
                    st,o,h=nxt(Ls[-1],r,rnd,p,60);cnt[k,p,st]=cnt.get((k,p,st),0)+1
                    if st=='SAT': print('FOUND r',r,'n',k,'p',p,[len(x) for x in Ls+[o]]);print(repr((Ls+[o],h)));sys.exit()
            if k==top: break
            st,o,_=nxt(Ls[-1],r,rnd,None,4)
            if o is None: break
            Ls.append(o)
    print(cnt,[len(x) for x in Ls])
