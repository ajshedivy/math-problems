# counts genus-0 rotation systems directly, and max over them of min face; compare with emb.cpp's embedding counts
import sys,itertools
tot=0
for l in sys.stdin:
    l=l.strip();n=ord(l[0])-63;bits=''.join(format(ord(c)-63,'06b') for c in l[1:]);k=0;adj=[[] for _ in range(n)]
    for j in range(1,n):
        for i in range(j):
            if bits[k]=='1':adj[i].append(j);adj[j].append(i)
            k+=1
    m=sum(map(len,adj))//2
    if any(True for _ in ()):pass
    # bridge test
    def conn(x,y):
        s={0};q=[0]
        while q:
            a=q.pop()
            for b in adj[a]:
                if {a,b}!={x,y} and b not in s:s.add(b);q.append(b)
        return len(s)==n
    if not all(conn(x,y) for x in range(n) for y in adj[x] if x<y):continue
    for rot in itertools.product(*[[ (a[0],)+p for p in itertools.permutations(a[1:])] for a in adj]):
        nx={}
        for v,r in enumerate(rot):
            for i,u in enumerate(r):nx[u,v]=(v,r[(i+1)%len(r)])
        seen=set();F=0
        for d in nx:
            if d not in seen:
                F+=1
                while d not in seen:seen.add(d);d=nx[d]
        tot+=n-m+F==2
print("brute embeddings",tot)
