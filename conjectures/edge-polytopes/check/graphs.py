"""Independent graph builders and Normaliz input writer (does not import check_edge.py)."""
import sys
def H(c,m):                      # hub 0, m odd cycles of length 2c+1
    E=[];n=1;L=2*c+1
    for i in range(m):
        E.append((0,n)); E+=[(n+j,n+(j+1)%L) for j in range(L)]; n+=L
    return n,E
def paths(base_n,base_E,lens):   # replace each edge of a multigraph by a path of given length
    n=base_n;E=[]
    for (a,b),l in zip(base_E,lens):
        prev=a
        for j in range(l-1): E.append((prev,n));prev=n;n+=1
        E.append((prev,b))
    return n,E
def S(m,k): return paths(2,[(0,1)]*m,[2*k]*m)
def Theta(m,k): return paths(2,[(0,1)]*m,[2*k-1]*m)
K4=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def graph(name):
    f,*a=name.split('_');a=list(map(int,a))
    if f=='K4': return paths(4,K4,[2*a[0]]*6 if len(a)==1 else a)
    return {'H':H,'S':S,'T':Theta}[f](*a)
def check(n,E):
    assert len({frozenset(e) for e in E})==len(E) and all(a!=b for a,b in E)   # simple
    adj=[[] for _ in range(n)]
    for a,b in E: adj[a].append(b);adj[b].append(a)
    seen={0};st=[0]
    while st:
        for w in adj[st.pop()]:
            if w not in seen: seen.add(w);st.append(w)
    assert len(seen)==n                                                       # connected
if __name__=='__main__':
    for name in sys.argv[1:]:
        n,E=graph(name);check(n,E)
        with open(name+'.in','w') as f:
            f.write('amb_space %d\npolytope %d\n'%(n+1,len(E)))
            for a,b in E:
                r=['0']*n;r[a]=r[b]='1';f.write(' '.join(r)+'\n')
            f.write('HilbertSeries\n')
        print(name,'vertices',n,'edges',len(E))
