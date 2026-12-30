# hill climbing on right-angled groups: args d k seed seconds
from ref_lib import *
import time
d,k,seed,T=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]); random.seed(seed); l=d+k+1
C=cyc(d,l);S=sta(d,l); t0=time.time(); N=0; best=(-99,)
def ev(com,v):
    global N
    G=RA(com); v=G.nf(v)
    if len(v)!=l: return None
    L={v}; Ls=[]
    for _ in range(d+1): L=set().union(*(G.cov(x) for x in L)); Ls.append(L)
    # choose the u's with most elements above at length l-2
    cnt={}
    import collections
    up={x:{x} for x in Ls[1]}; cur=up
    for q in range(2,d+1):
        n={}
        for x,s in cur.items():
            for y in G.cov(x): n[y]=n.get(y,frozenset())|s
        cur=n
    b=None
    for u in sorted(cur,key=lambda y:-len(cur[y]))[:3]:
        c,_=cdint(G,u,v); N+=1; assert leq(c,C); assert c!=C or d<4
        e=max(c[w]-S[w] for w in c if 'd' in w and w!='c'*(d-2)+'d')
        if b is None or e>b[0]: b=(e,u,v,sorted(map(sorted,com)))
    return b
while time.time()-t0<T:
    n=random.randint(3,8); p=random.choice([0,.15,.3,.5])
    com={frozenset(x) for x in itertools.combinations(range(n),2) if random.random()<p}
    v=[random.randrange(n) for _ in range(l)]; cur=ev(com,tuple(v)); stale=0
    while stale<60 and time.time()-t0<T:
        c2=set(com); v2=list(v)
        for _ in range(random.randint(1,2)):
            r=random.random()
            if r<.3: c2^={frozenset(random.sample(range(n),2))}
            elif r<.7: v2[random.randrange(l)]=random.randrange(n)
            else: i,j=random.sample(range(l),2); v2[i],v2[j]=v2[j],v2[i]
        e=ev(c2,tuple(v2))
        if e and (cur is None or e[0]>=cur[0]): stale=0 if cur is None or e[0]>cur[0] else stale+1; com,v,cur=c2,v2,e
        else: stale+=1
    if cur and cur[0]>best[0]: best=cur
print('d',d,'k',k,'tested',N,'best excess over Reading',best,flush=True)
