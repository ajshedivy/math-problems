# search: CM unconditional lattice of rank d+1 with |L| <= 3^d and a missing support
import itertools,sys,time,random
from pysat.solvers import Solver
from pysat.card import CardEnc
from check import Lat
D=4
def run(slots,maxhalf,missing_clause=True,tlimit=600,p=2,seed=0,log=True,fixed=False):
    """slots: list of supports (tuples in 0..D-1), sorted; presence vars; sum 2^(|S|-1) <= maxhalf"""
    t0=time.time(); n=len(slots); cnt=itertools.count(1); nv=lambda: next(cnt)
    pres=[nv() for _ in slots]
    SS=[frozenset(s) for s in slots]
    els=[(o,s) for o in range(n) for s in itertools.product((1,-1),repeat=len(slots[o]))]
    sg=[dict(zip(slots[o],s)) for o,s in els]; eid={e:i for i,e in enumerate(els)}; N=len(els)
    R={}; 
    def rel(x,y):
        o,q=els[x][0],els[y][0]
        if o==q: return None
        k=(o,q,tuple(sg[x][i]*sg[y][i] for i in sorted(SS[o]&SS[q])))
        if k not in R: R[k]=nv()
        return R[k]
    cl=set()
    add=lambda c: cl.add(tuple(sorted(set(c))))
    rel_=[[rel(x,y) for y in range(N)] for x in range(N)]
    for (o,q,k),v in list(R.items()): add([-v,pres[o]]); add([-v,pres[q]]); add([-v,-R[(q,o,k)]])
    reps=[min(eid[e] for e in els if e[0]==o) for o in range(n)]  # all + first
    reps=[eid[(o,(1,)*len(slots[o]))] for o in range(n)]
    B={}
    def between(x,w,y):
        a,b=rel_[x][w],rel_[w][y]
        if a is None or b is None: return None
        k=(a,b)
        if k not in B:
            v=nv(); B[k]=v; add([-v,a]); add([-v,b]); add([v,-a,-b])
        return B[k]
    # transitivity
    for x in reps:
        for w in range(N):
            if rel_[x][w] is None: continue
            for y in range(N):
                if rel_[w][y] is None: continue
                if els[y][0]==els[x][0]: 
                    add([-rel_[x][w],-rel_[w][y]]); continue
                add([-rel_[x][w],-rel_[w][y],rel_[x][y]])
    # ranks
    subs=[frozenset(c) for r in range(D) for c in itertools.combinations(range(D),r)]
    full=frozenset(range(D)); rk={}
    for I in subs:
        top=D-len(I)
        inn=[o for o in range(n) if not (SS[o]&I)]
        for o in inn:
            vs=[nv() for _ in range(top)]; rk[I,o]=vs   # vs[j]: rank=j+1
            add([-pres[o]]+vs)
            for a,b in itertools.combinations(vs,2): add([-a,-b])
        E=[x for x in range(N) if els[x][0] in inn]
        for o in inn:
            x=reps[o]; vs=rk[I,o]
            dn=[rel_[w][x] for w in E if rel_[w][x]]; upl=[rel_[x][w] for w in E if rel_[x][w]]
            for j in range(top):
                if j>=1: add([-pres[o],-vs[j]]+dn)
                if j<top-1: add([-pres[o],-vs[j]]+upl)
            for y in E:
                r=rel_[x][y]
                if not r: continue
                ws=rk[I,els[y][0]]
                for j in range(top):
                    for k in range(top):
                        if k<=j: add([-r,-vs[j],-ws[k]])
                        elif k>=j+2:
                            add([-r,-vs[j],-ws[k]]+[b for b in (between(x,w,y) for w in E if els[w][0] not in (els[x][0],els[y][0])) if b])
    # presence
    bys={}
    for o in range(n): bys.setdefault(slots[o],[]).append(o)
    for s,os_ in bys.items():
        for a,b in zip(os_,os_[1:]): add([-pres[b],pres[a]])
        if len(s) in (1,2,D): add([pres[os_[0]]])
    if missing_clause:
        firsts=[pres[os_[0]] for s,os_ in bys.items() if len(s)==3]
        trip=[c for c in itertools.combinations(range(D),3)]
        if all(t in bys for t in trip): add([-f for f in firsts])
    lits=[pres[o] for o in range(n) for _ in range(2**(len(slots[o])-1))]
    if fixed:
        for v in pres: add([v])
    elif len(lits)>maxhalf:
        topv=next(cnt); enc=CardEnc.atmost(lits,maxhalf,top_id=topv,encoding=1)
        for c in enc.clauses: add(c)
        cnt=itertools.count(enc.nv+1)
    s=Solver('cadical153',bootstrap_with=[list(c) for c in cl])
    if log: print('slots',n,'N',N,'clauses',len(cl),'vars',next(cnt),round(time.time()-t0,1),flush=True)
    nv=lambda: next(cnt)
    def addnow(c): s.add_clause(sorted(set(c)))
    it=0; stats={'lat':0,'conn':0,'hom':0}
    pend=[]
    while True:
        if time.time()-t0>tlimit: print('TIMEOUT',it,stats); return 'timeout'
        cl.clear()
        if not s.solve(): print('UNSAT',it,stats,round(time.time()-t0,1)); return None
        it+=1
        if log and it%100==0: print('it',it,stats,round(time.time()-t0,1),flush=True)
        mod=s.get_model(); tv=lambda v: v<=len(mod) and mod[v-1]>0
        P=[x for x in range(N) if tv(pres[els[x][0]])]
        ids={x:i+1 for i,x in enumerate(P)}; T=len(P)+1
        up={x:{y for y in P if rel_[x][y] and tv(rel_[x][y])} for x in P}; dn={x:set() for x in P}
        for x in P:
            for y in up[x]: dn[y].add(x)
        nadd=0
        # lattice violations
        Pr=[x for x in P if x in reps]
        viol=[]
        for x in Pr:
            for y in P:
                if y==x or y in up[x] or x in up[y]: continue
                C=up[x]&up[y]
                if len(C)<2: continue
                mins=[c for c in C if not (dn[c]&C)]
                if len(mins)>1:
                    for u,v in itertools.combinations(mins,2): viol.append((x,y,u,v))
        random.Random(seed+it).shuffle(viol)
        for x,y,u,v in viol[:400]:
            c=[-rel_[x][u],-rel_[x][v],-rel_[y][u],-rel_[y][v]]
            # w with x,y<=w<=u,v
            if rel_[x][y]: c+= [rel_[x][y],rel_[y][x]]
            if rel_[u][v]: c+= [rel_[u][v],rel_[v][u]]
            for w in range(N):
                if w in (x,y,u,v): continue
                fo=[rel_[x][w],rel_[y][w],rel_[w][u],rel_[w][v]]
                if any(f is None for f in fo): continue
                k=('q',)+tuple(sorted(fo))
                if k not in B:
                    z=nv(); B[k]=z
                    for f in fo: addnow([-z,f])
                c.append(B[k])
            # note: comparability case (e.g. y<x) handled via rel literals above
            addnow(c); nadd+=1
        stats['lat']+=nadd
        if nadd: continue
        # connectivity of intervals & homology
        lt=lambda i,j: False
        def lt(i,j):
            if i==j: return False
            if i==0 or j==T: return True
            if j==0 or i==T: return False
            return P[j-1] in up[P[i-1]]
        def act(i,g):
            if i in (0,T): return i
            o,sv=els[P[i-1]]; return ids[eid[(o,tuple(-a if c==g else a for c,a in zip(slots[o],sv)))]]
        L=Lat(T+1,lt,[[act(i,g) for i in range(T+1)] for g in range(D)])
        assert L.check_lattice() is True, L.check_lattice()
        u=L.check_uncond(); assert u is True,u
        bad=[]
        for x in [0]+[ids[r] for r in Pr]:
            for y in list(L.bits(L.up[x]&~(1<<x))):
                m=L.up[x]&L.dn[y]&~(1<<x)&~(1<<y)
                if not m: continue
                I=list(L.bits(m))
                # components
                seen=1<<I[0]; st=[I[0]]
                while st:
                    a=st.pop()
                    for b in L.bits((L.up[a]|L.dn[a])&m&~seen): seen|=1<<b; st.append(b)
                from_rank2=all(L.up[a]&m==1<<a for a in I)
                if seen!=m and not from_rank2: bad.append(('conn',x,y,[P[a-1] for a in L.bits(seen)],[P[a-1] for a in L.bits(m&~seen)]))
        memb=lambda x,w,y: [l for l in (None if x==0 else rel_[P[x-1]][w], None if y==T else rel_[w][P[y-1]])]
        for _,x,y,A,Bc in bad[:20]:
            # for a in A,b not in A in interval of rank>=3 -> exists crossing edge
            fromx=None if x==0 else P[x-1]; toy=None if y==T else P[y-1]
            def inside(w):
                r=[pres[els[w][0]]]
                if fromx is not None: r.append(rel_[fromx][w])
                if toy is not None: r.append(rel_[w][toy])
                return None if any(q is None for q in r) else r
            a,b=random.choice(A),random.choice(Bc)
            c=[-l for l in inside(a)+inside(b)]
            Aset=set(A)
            # interval must have rank >=3: a or b has a neighbour inside
            for aa in A:
                nb=[q for q in A if q in up[aa]]
                if nb: c+=[-rel_[aa][nb[0]]]+[-l for l in inside(aa)+inside(nb[0])]; break
            else:
                for aa in Bc:
                    nb=[q for q in Bc if q in up[aa]]
                    if nb: c+=[-rel_[aa][nb[0]]]+[-l for l in inside(aa)+inside(nb[0])]; break
            for e in range(N):
                if e in Aset: continue
                ie=inside(e)
                if ie is None: continue
                for aa in A:
                    if rel_[aa][e] is None: continue
                    for r in (rel_[aa][e],rel_[e][aa]):
                        fo=tuple(sorted(set(ie+[r]+inside(aa)))); 
                        if ('c',fo) not in B:
                            z=nv(); B[('c',fo)]=z
                            for f in fo: addnow([-z,f])
                        c.append(B[('c',fo)])
            addnow(c)
        stats['conn']+=min(20,len(bad))
        if bad: continue
        r=L.check_CM(p)
        if r is True:
            print('FOUND size',T+1,'it',it,stats,round(time.time()-t0,1)); return L,[els[x] for x in P],slots
        stats['hom']+=1
        x,y,h=r
        m=L.up[x]&L.dn[y]&~(1<<x)&~(1<<y); I=[P[a-1] for a in L.bits(m)]; Iset=set(I)
        fromx=None if x==0 else P[x-1]; toy=None if y==T else P[y-1]
        c=set()
        for w in range(N):
            l=[pres[els[w][0]]]+([] if fromx is None else [rel_[fromx][w]])+([] if toy is None else [rel_[w][toy]])
            if any(q is None for q in l): continue
            if w in Iset: c|={-q for q in l}
            else:
                # w not inside: some literal false; blocked by first false literal
                f=[q for q in l if not tv(q)][0]; c.add(f)
        for a,b in itertools.permutations(I,2):
            q=rel_[a][b]
            if q: c.add(-q if tv(q) else q)
        s.add_clause(list(c))
        if log and stats['hom']%200==0: print(it,stats,'size',T+1,h,(x,y),round(time.time()-t0,1),flush=True)
if __name__=='__main__':
    c1,c2,c3,c4,half,tl=map(int,sys.argv[1:7])
    slots=[]
    for r,c in ((1,c1),(2,c2),(3,c3),(4,c4)):
        for s in itertools.combinations(range(D),r): slots+= [s]*c
    out=run(slots,half,tlimit=tl)
    if out and out!='timeout':
        import pickle; pickle.dump((out[0].up,out[0].perms,out[1],out[2]),open('found_%d.pkl'%out[0].N,'wb'))
