# CEGAR: H on parts of given sizes; optional cyclic symmetry given by m: sizes are grouped as t orbits (size list for orbit reps), no twist, plus fixed parts
import sys,itertools,time,random
from pysat.solvers import Cadical153,Glucose4
def search(orb,m,fixed,TL,seed=0):
    P=[];pos={};N=0
    for o,s in enumerate(orb):
        for i in range(m): P.append([(o,i,j) for j in range(s)])
    for q,s in enumerate(fixed): P.append([('f',q,j) for j in range(s)])
    ids={v:i for i,v in enumerate(v for p in P for v in p)};N=len(ids);k=len(P)
    rot=lambda v,r:v if v[0]=='f' else (v[0],(v[1]+r)%m,v[2])
    pt={ids[v]:i for i,p in enumerate(P) for v in p};PP=[[ids[v] for v in p] for p in P]
    pw=[[0]*N for _ in range(m)]
    for v,i in ids.items():
        for r in range(m): pw[r][i]=ids[rot(v,r)]
    n=0;e={};rnd=random.Random(seed)
    prs=[(a,b) for a,b in itertools.combinations(range(N),2) if pt[a]!=pt[b]];rnd.shuffle(prs)
    for a,b in prs:
        if (a,b) not in e:
            n+=1
            for q in pw: e[q[a],q[b]]=e[q[b],q[a]]=n
    S=Cadical153();done=set();Ds=list(itertools.combinations(range(k),2));rnd.shuffle(Ds)
    for D in Ds:
        if D in done: continue
        for q in pw: done.add(tuple(sorted((pt[q[PP[D[0]][0]]],pt[q[PP[D[1]][0]]]))))
        z={}
        for p in range(k):
            if p not in D:
                for v in PP[p]: n+=1;z[v]=n
                S.add_clause([z[v] for v in PP[p]])
        for a,b in itertools.combinations(z,2):
            if pt[a]!=pt[b]: S.add_clause([-z[a],-z[b],-e[a,b]])
    reps=[o*m for o in range(len(orb))]+list(range(m*len(orb),k));T=time.time()+TL;it=0
    while time.time()<T:
        if not S.solve_limited(expect_interrupt=False): return False,it
        M=S.get_model();h=[(a,b) for a,b in e if a<b and M[e[a,b]-1]>0];bad=False
        for w in reps:
            s=Glucose4()
            for p in range(k):
                if p!=w: s.add_clause([v+1 for v in PP[p]])
            for a,b in h:
                if pt[a]!=w and pt[b]!=w: s.add_clause([-a-1,-b-1])
            for r in range(4):
                s.set_phases([rnd.choice([1,-1])*(v+1) for v in range(N)])
                if not s.solve(): break
                bad=True;mm=s.get_model();tr=[]
                for p in range(k):
                    if p!=w: tr.append(rnd.choice([v for v in PP[p] if mm[v]>0]))
                S.add_clause(sorted({e[a,b] for a,b in itertools.combinations(tr,2)}))
            s.delete()
        it+=1
        if not bad: return (PP,h),it
    return None,it
if __name__=='__main__':
    orb=eval(sys.argv[1]);m=int(sys.argv[2]);fx=eval(sys.argv[3]);TL=float(sys.argv[4])
    r,it=search(orb,m,fx,TL);k=len(orb)*m+len(fx);N=sum(orb)*m+sum(fx)
    print('k',k,'N',N,orb,m,fx,'it',it,'timeout' if r is None else r and (len(r[1]),r[1]),flush=True)
