import random,sys,time
from itertools import combinations,permutations
from ortools.sat.python import cp_model
r=2
def spaces(s):
    """linear spaces on range(s) with point degree <=3 (labelled), as lists of lines"""
    V=range(s);out=[[tuple(V)]]
    if s==3: out.append([(0,1),(0,2),(1,2)])
    if s==4:
        out.append(list(combinations(V,2)))
        for a in V:
            R=[x for x in V if x!=a];out.append([tuple(R)]+[tuple(sorted((a,x))) for x in R])
    if s==5:
        for c in V:
            R=[x for x in V if x!=c];a=R[0]
            for b in R[1:]:
                o=[x for x in R[1:] if x!=b];out.append([tuple(sorted((c,a,b))),tuple(sorted((c,)+tuple(o)))]+[tuple(sorted((x,y))) for x in (a,b) for y in o])
    if s in(6,7):
        fano=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)];seen=set()
        for p in permutations(range(7)):
            L=frozenset(frozenset(p[i] for i in l) for l in fano)
            if L in seen: continue
            seen.add(L)
            if s==7: out.append([tuple(sorted(l)) for l in L])
        if s==6: out+= [[tuple(sorted(x for x in l if x!=6)) for l in L] for L in seen]
    return out
SP={s:spaces(s) for s in range(3,8)}
def getsp(s): return SP.get(s) or [[tuple(range(s))]]
def over(P,z): return [x for x,e in enumerate(P) if z in e]
def finish(level,E):
    out=[tuple(sorted(e)) for e in E];up=[0]*len(level)
    for e in out:
        for x in e: up[x]+=1
    for x in range(len(level)):
        k=len(level[x])+r-up[x];assert k>=0;out+=[(x,)]*k
    return out
def randext(low,P,psplit):
    """P covers 'low' level; random split"""
    bud=[r]*len(P);E=[];ws=list(range(len(low)));random.shuffle(ws)
    for w in ws:
        S=over(P,w);opts=getsp(len(S));pick=opts[0]
        if random.random()<psplit:
            for _ in range(10):
                o=random.choice(opts);c=[sum(i in l for l in o)-1 for i in range(len(S))]
                if all(c[i]<=bud[S[i]] for i in range(len(S))): pick=o;break
        for i in range(len(S)): bud[S[i]]-=sum(i in l for l in pick)-1
        E+=[tuple(S[i] for i in l) for l in pick]
    return finish(P,E)
def solve(low,P,tl):
    m=cp_model.CpModel();n=len(P);cost=[[] for _ in range(n)];inc=[[] for _ in range(n)]
    B=[m.NewBoolVar(f'B{z}') for z in range(n)];Hs=[];rec=[]
    for z in range(n):
        if len(P[z])>5: m.Add(B[z]==0)
    for w in range(len(low)):
        S=over(P,w);ts=[]
        for o in getsp(len(S)):
            t=m.NewBoolVar('t');ts.append(t)
            for i in range(len(S)):
                c=sum(i in l for l in o)-1
                if c: cost[S[i]].append(c*t)
            for l in o:
                L=[S[i] for i in l];h=m.NewBoolVar('h');m.AddImplication(h,t);Hs.append(h);rec.append((t,h,L))
                for z in L: inc[z].append(h)
                m.Add(sum(B[z] for z in L)==1).OnlyEnforceIf(h)
                m.Add(sum(B[z] for z in L)<=1).OnlyEnforceIf(t)
        m.AddExactlyOne(ts)
    pv=[]
    for z in range(n):
        p=m.NewIntVar(0,r,'p');pv.append(p);m.Add(sum(cost[z])+p<=r);m.Add(p<=2*B[z])
        C=m.NewIntVar(0,6,'C');m.Add(sum(inc[z])+p==4*B[z]+2*C);m.Add(C==0).OnlyEnforceIf(B[z])
    m.Add(sum(Hs)>=1)
    s=cp_model.CpSolver();s.parameters.max_time_in_seconds=tl;s.parameters.num_workers=1
    st=s.Solve(m)
    if st in(cp_model.OPTIMAL,cp_model.FEASIBLE):
        return 'SAT',[(L,s.Value(h)) for t,h,L in rec if s.Value(t)],[z for z in range(n) if s.Value(B[z])],[s.Value(p) for p in pv]
    return s.StatusName(st),None,None,None
if __name__=='__main__':
    T=time.time();lim=float(sys.argv[1]);top=int(sys.argv[2]);random.seed(int(sys.argv[3]));cnt={}
    while time.time()-T<lim:
        Ls=[[()],[(0,)]*r]
        for k in range(top-1): Ls.append(randext(Ls[-2],Ls[-1],random.choice([0.3,.7,1,1])))
        for k in range(2,len(Ls)):
            st,a,b,p=solve(Ls[k-1],Ls[k],20);cnt[k,st]=cnt.get((k,st),0)+1
            if st=='SAT':
                print('FOUND level',k,[len(x) for x in Ls[:k+1]]);print(repr((Ls[:k+1],a,b,p)));sys.exit()
    print(cnt,[len(x) for x in Ls])
