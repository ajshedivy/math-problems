"""Independent exact maximum of |S|, S in [1,n], with no x+by=b^2z. CP-SAT, proved optimal.
usage: exact.py b nlo nhi step mode   mode=rep (repeats count) | distinct (only x,y,z all different count)"""
import sys,time
from ortools.sat.python import cp_model
b,lo,hi,st=map(int,sys.argv[1:5]); mode=sys.argv[5]; lim=float(sys.argv[6]) if len(sys.argv)>6 else 50
def inA(v):
    k=0
    while v%b==0: v//=b;k+=1
    return k%3==0
t0=time.time(); ok=bad=0; badl=[]; last=None
for n in range(lo,hi+1,st):
    if time.time()-t0>lim: break
    m=cp_model.CpModel(); s=[None]+[m.NewBoolVar(str(i)) for i in range(1,n+1)]
    for y in range(1,n+1):
        for z in range(1,n+1):
            x=b*b*z-b*y
            if 1<=x<=n:
                T={x,y,z}
                if mode=='distinct' and len(T)<3: continue
                m.AddBoolOr([s[i].Not() for i in T])
    m.Maximize(sum(s[1:])); S=cp_model.CpSolver(); S.parameters.num_workers=1; S.parameters.max_time_in_seconds=30
    r=S.Solve(m)
    if r!=cp_model.OPTIMAL: print('unsolved n',n); continue
    a=sum(map(inA,range(1,n+1))); v=round(S.ObjectiveValue()); last=n
    if v==a: ok+=1
    else: bad+=1; badl.append((n,v,a))
print(f'b={b} {mode}: n {lo}..{last} step {st}: equal {ok}, different {bad}',badl[:6])
