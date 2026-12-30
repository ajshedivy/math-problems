# own check of the two new colourings, from the definition; written from the note's formulas only
def ok(V,col,t):
    if set(col.values())!=set(range(t)): return False
    at={v:[] for v in V}
    for e,c in col.items():
        for v in e: at[v].append(c)
    for v,cs in at.items():
        s=set(cs)
        if len(s)!=len(cs) or not s: return False
        if len(s)<t and sum((c-1)%t not in s for c in s)!=1: return False
    return True
def kappa(m,x,y): # circle method, m even
    q=m-1
    if y==q: return 2*x%q
    if x==q: return 2*y%q
    return (x+y)%q
n1=0
for m in [1]+list(range(2,31,2)):
    for k in range(3,9 if m<14 else 5):
        T=2*m-1; t=k*T; V=[(i,x) for i in range(k) for x in range(m)]; col={}
        for i in range(k):
            for x in range(m):
                for y in range(m):
                    if x<y: col[frozenset([(i,x),(i,y)])]=(i*T+m+kappa(m,x,y))%t
                    e=frozenset([(i,x),((i+1)%k,y)]); assert e not in col; col[e]=(i*T+2*m-1+(x+y)%m)%t
        assert ok(V,col,t),(m,k); n=k*m
        assert len(col)*2==n*(3*m-1)
        if k==3: assert len(col)==n*(n-1)//2 and t==2*n-3
        n1+=1
n2=0
for m in range(2,25):
    for n in range(2,25):
        col={frozenset([('x',i),('y',j)]):i+j for i in range(m) for j in range(n)}
        col[frozenset([('x',m-1),('y',0)])]=m+n-1
        assert ok([('x',i) for i in range(m)]+[('y',j) for j in range(n)],col,m+n); n2+=1
print("ring colourings",n1,"K_mn",n2,"all pass")
# negative control
col[frozenset([('x',m-1),('y',0)])]=m-1
print("control without recolour:",ok([('x',i) for i in range(m)]+[('y',j) for j in range(n)],col,m+n))
