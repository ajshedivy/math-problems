import itertools,random,sys,time
from ortools.sat.python import cp_model
def solve(ws,tl=10):
    cl=list(itertools.product(*[range(len(w)) for w in ws])); W=[]
    for p in cl:
        x=1
        for i,a in enumerate(p): x*=ws[i][a]
        W.append(x)
    n=len(cl); nb=[[j for j in range(n) if all(a!=b for a,b in zip(cl[i],cl[j]))] for i in range(n)]
    m=cp_model.CpModel(); y=[m.NewBoolVar('') for _ in cl]
    for i in range(n):
        for j in nb[i]:
            if i<j: m.AddBoolOr([y[i].Not(),y[j].Not()])
    m.Maximize(sum(W[i]*y[i] for i in range(n))); s=cp_model.CpSolver(); s.parameters.num_workers=1; s.parameters.max_time_in_seconds=tl
    r=s.Solve(m); 
    if r!=cp_model.OPTIMAL: return None
    al=round(s.ObjectiveValue())
    m=cp_model.CpModel(); y=[m.NewBoolVar('') for _ in cl]; z=[m.NewBoolVar('') for _ in cl]
    for i in range(n):
        m.AddBoolOr([y[i].Not(),z[i].Not()])
        for j in nb[i]:
            m.AddImplication(y[i],y[j].Not()); m.AddImplication(y[i],z[j].Not())
        ms=[]
        for q in nb[i]:
            v=m.NewBoolVar(''); ms.append(v)
            m.AddImplication(v,y[q].Not())
            if W[q]==1: m.AddImplication(v,z[q].Not())
            for r in nb[q]:
                if r!=i: m.AddImplication(v,y[r].Not()); m.AddImplication(v,z[r].Not())
        m.AddBoolOr(ms+[z[i].Not()])
    m.Add(sum(W[i]*y[i]+z[i] for i in range(n))>=al+1)
    s=cp_model.CpSolver(); s.parameters.num_workers=1; s.parameters.max_time_in_seconds=tl
    r=s.Solve(m)
    if r==cp_model.INFEASIBLE: return al,'ok'
    if r in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return al,'VIOL',[(cl[i],'y' if s.Value(y[i]) else 'z') for i in range(n) if s.Value(y[i]) or s.Value(z[i])]
    return al,'?'
if __name__=='__main__':
    parts=[w for k in (2,3,4) for w in itertools.combinations_with_replacement((1,2,3),k)]
    t=time.time(); c=0
    for a,b in itertools.combinations_with_replacement(parts,2):
        r=solve([a,b]); c+=1
        if r is None or r[1]!='ok': print(a,b,r,flush=True)
        if time.time()-t>40: break
    print(c)
    t=time.time(); c=0; small=[w for w in parts if len(w)<4 and sum(w)<=5]
    L=list(itertools.combinations_with_replacement(small,3)); L.sort(key=lambda x:sum(map(sum,x)))
    for w in L:
        r=solve(w); c+=1
        if r is None or r[1]!='ok': print(w,r,flush=True)
        if time.time()-t>50: break
    print(c)
