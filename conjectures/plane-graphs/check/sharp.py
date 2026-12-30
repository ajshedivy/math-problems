# own check of the sharpness family: C_g plus two l-edge paths between vertices at distance h=g//2; faces l+h and l+g-h
from collections import deque
c=0
for g in range(3,13):
    h=g//2
    for l in range(g+(g%2==0),g+20,2):
        E=[(i,(i+1)%g) for i in range(g)]; n=g
        for _ in range(2):
            p=[0]+list(range(n,n+l-1))+[h]; n+=l-1; E+=list(zip(p,p[1:]))
        a=[[] for _ in range(n)]
        for x,y in E:a[x].append(y);a[y].append(x)
        D=0;gi=999
        for s in range(n):
            d={s:0};par={s:-1};q=deque([s])
            while q:
                x=q.popleft()
                for y in a[x]:
                    if y not in d:d[y]=d[x]+1;par[y]=x;q.append(y)
                    elif par[x]!=y:gi=min(gi,d[x]+d[y]+1)
            D=max(D,max(d.values()))
        mu=min(l+h,l+g-h); assert gi==g and D==mu-h,(g,l,D,gi); c+=1
print("sharp family ok",c)
