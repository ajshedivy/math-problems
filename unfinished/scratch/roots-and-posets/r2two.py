import sys,time,random
from itertools import combinations
from ortools.sat.python import cp_model
r=2
def ups(P,k): # P[k] elements list of tuples lower covers; returns for each elt of rank k-1 its uppers
    u=[[] for _ in P[k-1]]
    for i,e in enumerate(P[k]):
        for c in e:u[c].append(i)
    return u
def step(P,n1,tl=20,rnd=None):
    """given P_0..P_{n1}; choose line structure over P_{n1-1} for P_{n1+1} and X"""
    up=ups(P,n1);V=len(P[n1]);d=[len(e) for e in P[n1]]
    m=cp_model.CpModel();S=[m.NewBoolVar(f'S{v}') if 2<=d[v]<=5 else 0 for v in range(V)]
    ys={};xs={};deg=[[] for _ in range(V)];xd=[[] for _ in range(V)]
    ew=[{2:0,3:1}.get(x,2) for x in d]
    for c,U in enumerate(up):
        cov={}
        for k in range(2,len(U)+1):
            for L in combinations(U,k):
                y=ys[c,L]=m.NewBoolVar('');x=xs[c,L]=m.NewBoolVar('');m.AddImplication(x,y)
                for q in combinations(L,2):cov.setdefault(q,[]).append(y)
                for v in L:deg[v].append(y);xd[v].append(x)
                m.Add(sum(S[v] for v in L)==1).OnlyEnforceIf(x)
                m.Add(sum(ew[v]*S[v] for v in L)<=2).OnlyEnforceIf([y,x.Not()])
        for q in cov.values():m.AddExactlyOne(q)
    sx=[]
    for v in range(V):
        s=m.NewIntVar(0,2,'');sx.append(s);m.Add(s+sum(deg[v])<=d[v]+r)
        if not isinstance(S[v],int):
            m.Add(s<=2*S[v]);m.Add(sum(xd[v])+s==4).OnlyEnforceIf(S[v])
            h=m.NewIntVar(0,10,'');m.Add(sum(xd[v])==2*h).OnlyEnforceIf(S[v].Not())
        else:
            m.Add(s==0);h=m.NewIntVar(0,10,'');m.Add(sum(xd[v])==2*h)
    m.AddBoolOr([s for s in S if not isinstance(s,int)] or [m.NewConstant(0)])
    sol=cp_model.CpSolver();sol.parameters.num_workers=1;sol.parameters.max_time_in_seconds=tl
    st=sol.StatusName(sol.Solve(m))
    if st in('OPTIMAL','FEASIBLE'):
        lines=[(L,sol.Value(xs[c,L])) for (c,L),y in ys.items() if sol.Value(y)]
        out=[(L,xv) for L,xv in lines]
        for v in range(V):
            k=d[v]+r-sum(v in L for L,_ in lines);a=sol.Value(sx[v]);out+=[((v,),1)]*a+[((v,),0)]*(k-a)
        return st,out,[v for v in range(V) if not isinstance(S[v],int) and sol.Value(S[v])]
    return st,None,None
def linear_spaces(U,rnd,bud,mode):
    """random linear space on U respecting budget of extras; returns lines"""
    for _ in range(30):
        rem=set(combinations(U,2));lines=[]
        if rnd.random()<mode or len(U)<3: return [tuple(U)] 
        pts=U[:]
        while rem:
            a,b=rnd.choice(sorted(rem));L=[a,b];o=[u for u in U if u not in L];rnd.shuffle(o);stop=rnd.random()
            for u in o:
                if all(tuple(sorted((u,w))) in rem for w in L) and rnd.random()>stop: L.append(u)
            L=tuple(sorted(L));lines.append(L)
            for q in combinations(L,2):rem.discard(q)
        dg={u:sum(u in L for L in lines)-1 for u in U}
        if all(dg[u]<=bud[u] for u in U):
            for u in U: bud[u]-=dg[u]
            return lines
    return [tuple(U)]
def grow(P,rnd,mode):
    n=len(P)-1;up=ups(P,n);bud={v:r for v in range(len(P[n]))};out=[]
    o=list(range(len(up)));rnd.shuffle(o)
    for c in o: 
        if len(up[c])>1: out+=linear_spaces(up[c],rnd,bud,mode)
        else: out+=[]
    out=[L for L in out if len(L)>1]
    for v in range(len(P[n])):
        k=len(P[n][v])+r-sum(v in L for L in out);assert k>=0;out+=[(v,)]*k
    return P+[out]
if __name__=='__main__':
    rnd=random.Random(int(sys.argv[1]));T=time.time();lim=float(sys.argv[2]);mx=int(sys.argv[3]);cnt={}
    while time.time()-T<lim:
        P=[[()],[(0,)]*r];mode=rnd.choice([.3,.5,.7,.9,1])
        for n in range(1,mx+1):
            if n>=2:
                st,o,S=step(P,n);cnt[n,len(P[n]),st]=cnt.get((n,len(P[n]),st),0)+1
                if o:
                    print('FOUND n1=',n,[len(x) for x in P],len(o));print(repr(P));print(repr(o));print(S);sys.exit()
            P=grow(P,rnd,mode)
            if len(P[-1])>150:break
    agg={}
    for (n,s,st),c in cnt.items():agg[n,st]=agg.get((n,st),0)+c
    print(agg)
