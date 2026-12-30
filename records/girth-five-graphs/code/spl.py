import sys,random
from collections import Counter
random.seed(1)
for f in sys.argv[1:]:
    E=[tuple(map(int,l.split())) for l in open(f)];n=max(map(max,E))+1
    adj=[set() for _ in range(n)]
    for a,b in E:adj[a].add(b);adj[b].add(a)
    best=0
    for t in range(60):
        s=[random.random()<.5 for _ in range(n)];ch=True
        while ch:
            ch=False
            for v in range(n):
                if sum(s[u]==s[v] for u in adj[v])*2>len(adj[v]):s[v]=not s[v];ch=True
        c=sum(s[a]!=s[b] for a,b in E)
        if c>best:best=c;S=s[:]
    print(f,n,len(E),"cross",best,"deg",sorted(Counter(map(len,adj)).items()))
    for z in (0,1):
        V=[v for v in range(n) if S[v]==z]
        print(" side",len(V),"(cross,inner):",sorted(Counter((sum(S[u]!=z for u in adj[v]),sum(S[u]==z for u in adj[v])) for v in V).items()))
