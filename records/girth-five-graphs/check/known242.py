"""Build math0's published full order-11 construction: 1331 + 11*(15+16) = 1672 edges on 242 vertices (line distances 1,3; point distances 2,4,5)."""
import sys
q=11
def best(D):
    E=[(i,(i+d)%q) for d in D for i in range(q)]; adj=[0]*q; b=[0,None]; cap={2:15,3:16}[len(D)]
    def rec(k,m,S):
        if m>b[0]: b[0]=m;b[1]=list(S)
        if b[0]>=cap or m+len(E)-k<=b[0]: return
        u,v=E[k]; N=0
        for l in range(q):
            if adj[u]>>l&1: N|=adj[l]
        if not adj[u]&adj[v] and not N&adj[v]&~(1<<u):
            adj[u]|=1<<v;adj[v]|=1<<u; rec(k+1,m+1,S+[(u,v)]); adj[u]^=1<<v;adj[v]^=1<<u
        rec(k+1,m,S)
    rec(0,0,[]); return b[1]
A,B=best((1,3)),best((2,4,5)); E=[(a*q+b,121+x*q+(a*x+b)%q) for a in range(q) for b in range(q) for x in range(q)]
for c in range(q): E+=[(c*q+u,c*q+v) for u,v in A]+[(121+c*q+u,121+c*q+v) for u,v in B]
if len(sys.argv)>1: print('known242',242,len(E),*[x for e in E for x in e])
else:
    for e in E: print(*e)
