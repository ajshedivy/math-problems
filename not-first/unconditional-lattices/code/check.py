# Exact checker for unconditional lattices. Elements 0..N-1, le[x] = bitmask of y>=x (up-sets), involutions as perms.
import itertools,sys
def homology_dims(ch, p):
    """reduced Betti numbers over F_p of complex given as list by dim of simplices (sorted tuples); ch[0]=[()]"""
    ranks=[]
    for k in range(1,len(ch)):
        idx={s:i for i,s in enumerate(ch[k-1])}
        piv={}; r=0
        for s in ch[k]:
            col={}
            for j in range(len(s)):
                col[idx[s[:j]+s[j+1:]]]=(1 if j%2==0 else p-1)
            while col:
                m=max(col)
                if m not in piv:
                    inv=pow(col[m],-1,p); piv[m]={a:b*inv%p for a,b in col.items()}; r+=1; break
                c=col[m]
                for a,b in piv[m].items():
                    v=(col.get(a,0)-c*b)%p
                    if v: col[a]=v
                    else: col.pop(a,None)
        ranks.append(r)
    ranks.append(0); out=[]
    prev=0
    for k in range(len(ch)):
        out.append(len(ch[k])-prev-ranks[k]); prev=ranks[k]
    return out  # out[k] = dim H~_{k-1}
class Lat:
    def __init__(s,N,lt,perms):
        # lt(x,y) strict order incl. bottom, top
        s.N=N; s.perms=perms
        s.up=[0]*N; s.dn=[0]*N
        for x in range(N):
            for y in range(N):
                if x==y or lt(x,y): s.up[x]|=1<<y; s.dn[y]|=1<<x
    def lt(s,x,y): return x!=y and s.up[x]>>y&1
    def check_order(s):
        for x in range(s.N):
            for y in range(s.N):
                if s.up[x]>>y&1:
                    assert s.up[y]&~s.up[x]==0
                    if x!=y: assert not s.up[y]>>x&1
    def bits(s,m):
        while m:
            b=m&-m; yield b.bit_length()-1; m^=b
    def check_lattice(s):
        ups=set(s.up)
        for x in range(s.N):
            for y in range(x):
                if s.up[x]&s.up[y] not in ups: return (x,y)
        dns=set(s.dn)
        for x in range(s.N):
            for y in range(x):
                if s.dn[x]&s.dn[y] not in dns: return ('meet',x,y)
        return True
    def graded_rank(s,elts):
        """returns rank if subposet (with 0,1) graded, else None"""
        m=0
        for e in elts: m|=1<<e
        order=sorted(elts,key=lambda e:bin(s.dn[e]&m).count('1'))
        rk={}
        for e in order:
            below=s.dn[e]&m&~(1<<e); cov=[b for b in s.bits(below) if s.up[b]&below==1<<b]
            if not cov: rk[e]=0; continue
            rs={rk[b] for b in cov}
            if len(rs)>1: return None
            rk[e]=rs.pop()+1
        return rk[order[-1]]
    def chains(s,m,k=None):
        out=[[()]]; 
        cur=[((),m)]
        while cur:
            nxt=[]
            for c,av in cur:
                for e in s.bits(av): nxt.append((c+(e,),av&s.up[e]&~(1<<e)))
            if not nxt: break
            out.append([c for c,_ in nxt]); cur=nxt
        return out
    def supp(s,x): return frozenset(i for i,p in enumerate(s.perms) if p[x]!=x)
    def check_uncond(s):
        d=len(s.perms); N=s.N
        for p in s.perms:
            assert sorted(p)==list(range(N)) and all(p[p[x]]==x for x in range(N))
            for x in range(N):
                for y in range(N): assert (s.up[x]>>y&1)==(s.up[p[x]]>>p[y]&1)
        for p in s.perms:
            for q in s.perms: assert all(p[q[x]]==q[p[x]] for x in range(N))
        for r in range(d+1):
            for I in itertools.combinations(range(d),r):
                L=[x for x in range(N) if all(s.perms[i][x]==x for i in I)]
                def sI(x):
                    for i in I: x=s.perms[i][x]
                    return x
                if r and [x for x in range(N) if sI(x)==x]!=L: return ('fix',I)
                if s.graded_rank(L)!=d+1-r: return ('rank',I,s.graded_rank(L))
        return True
    def check_CM(s,p,verbose=0):
        full=(1<<s.N)-1
        # orbit representatives for lower endpoint
        seen=set(); res=True; info={}
        def orb(x):
            o={x}; st=[x]
            while st:
                a=st.pop()
                for q in s.perms:
                    if q[a] not in o: o.add(q[a]); st.append(q[a])
            return o
        for x in range(s.N):
            if x in seen: continue
            seen|=orb(x)
            for y in s.bits(s.up[x]&~(1<<x)):
                m=s.up[x]&s.dn[y]&~(1<<x)&~(1<<y)
                ch=s.chains(m)
                h=homology_dims(ch,p)
                if any(h[:-1]): return (x,y,h)
                info[(x,y)]=h
        s.info=info
        return True
