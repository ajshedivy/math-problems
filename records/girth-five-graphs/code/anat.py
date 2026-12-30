import random,sys
from collections import Counter
random.seed(3)
def cliques(N,V):
    out=[]
    def bk(R,P,X):
        if not P and not X:out.append(R);return
        u=max(P|X,key=lambda u:len(P&N[u]))
        for v in list(P-N[u]):
            bk(R+[v],P&N[v],X&N[v]);P=P-{v};X=X|{v}
    bk([],set(V),set());return out
for f in sys.argv[1:]:
    E=[tuple(map(int,l.split())) for l in open(f)];n=max(map(max,E))+1
    adj=[set() for _ in range(n)]
    for a,b in E:adj[a].add(b);adj[b].add(a)
    best=0
    for t in range(80):
        s=[random.random()<.5 for _ in range(n)];ch=True
        while ch:
            ch=False
            for v in range(n):
                if sum(s[u]==s[v] for u in adj[v])*2>len(adj[v]):s[v]=not s[v];ch=True
        c=sum(s[a]!=s[b] for a,b in E)
        if c>best:best=c;S=s[:]
    print(f,n,len(E),"cross",best)
    for z in(0,1):
        V=[v for v in range(n) if S[v]==z];X={v:{u for u in adj[v] if S[u]!=z} for v in V}
        N={a:{b for b in V if b!=a and not X[a]&X[b]} for a in V}
        inner=sum(1 for a,b in E if S[a]==S[b]==z)
        cl=cliques(N,V);cc=Counter(map(len,cl))
        print(" side",len(V),"inner",inner,"noncol",sorted(Counter(len(N[v]) for v in V).items()),"cl",sorted((k,v) for k,v in cc.items() if k>=6))
        rem=set(V);P=[]
        while True:
            c=max(([x for x in c if x in rem] for c in cl),key=len,default=[])
            if len(c)<5:break
            P.append((len(c),sum(1 for a in c for b in c if a<b and b in adj[a])));rem-=set(c)
        print("  blocks(size,inner):",P,"left",len(rem))
