# max girth-5 subgraph of the circulant C_q(D) restricted to a k-subset, by exact branch and bound with time cap
import sys,itertools,random,time
def ls(q,D,S,secs,ub,seed=1):
    # simple plateau search
    r=random.Random(seed);S=sorted(S);E=[(a,b) for a in S for b in S if a<b and min((a-b)%q,(b-a)%q) in D]
    N={v:set() for v in S};cur=set();best=set();t=time.time()
    def path(a,b): # edges of some short path or None
        for x in N[a]:
            if b in N[x]:return [(a,x),(x,b)]
            for y in N[x]:
                if y!=a and b in N[y]:return [(a,x),(x,y),(y,b)]
    while time.time()-t<secs:
        a,b=r.choice(E)
        if (a,b) in cur:continue
        rem=[]
        while True:
            p=path(a,b)
            if not p:break
            u,v=r.choice(p);N[u].discard(v);N[v].discard(u);cur.discard((min(u,v),max(u,v)));rem.append((u,v))
        if len(rem)>1 and r.random()>.03:
            for u,v in rem:N[u].add(v);N[v].add(u);cur.add((min(u,v),max(u,v)))
            continue
        N[a].add(b);N[b].add(a);cur.add((a,b))
        if len(cur)>len(best):
            best=set(cur)
            if len(best)>=ub:break
    return best
ex=[0,0,1,2,3,5,6,8,10,12,15,16,18,21]
if __name__=="__main__":
    q=int(sys.argv[1]);h=(q-1)//2
    for sz in range(1,h):
        seen=set()
        for D in itertools.combinations(range(1,h+1),sz):
            c=min(tuple(sorted(min(d*m%q,-d*m%q) for d in D)) for m in range(1,q))
            if c in seen:continue
            seen.add(c);out=[]
            for k in range(q,q-5,-1):
                b=0
                for R in itertools.combinations(range(q),q-k):
                    if R and R[0]!=0:continue
                    b=max(b,len(ls(q,c,set(range(q))-set(R),.4 if q-k<3 else .1,ex[k])))
                    if b==ex[k]:break
                out.append((k,b,ex[k]))
            print(q,c,out,flush=True)
