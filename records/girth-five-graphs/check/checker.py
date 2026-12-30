"""Independent girth>=5 checker. Two separate methods: (A) common-neighbour counts from bitsets,
(B) BFS girth from every vertex. Usage: checker.py DIR  | checker.py --selftest"""
import sys,os,re,random
from collections import deque
def parse(path):
    E=[]
    for ln,l in enumerate(open(path),1):
        if not l.strip(): continue
        if not re.fullmatch(r'\s*\d+[ ,]+\d+\s*',l): raise ValueError(f'{path}:{ln}: bad line {l!r}')
        E.append(tuple(map(int,re.findall(r'\d+',l))))
    return E
def check(n,m,E):
    bad=[]
    if any(a==b for a,b in E): bad.append('loop')
    S={frozenset(e) for e in E if e[0]!=e[1]}
    if len(S)!=len(E): bad.append('duplicate/loop lines')
    if len(S)!=m: bad.append(f'{len(S)} distinct edges, claimed {m}')
    V={v for e in E for v in e}
    if V and (min(V)<0 or max(V)>=n): bad.append('label out of range')
    if len(V)!=n: bad.append(f'{len(V)} vertices touched, claimed {n}')
    adj={v:0 for v in V}
    for e in S:
        a,b=e; adj[a]|=1<<b; adj[b]|=1<<a
    L=sorted(V); tri=c4=0
    for i,a in enumerate(L):
        for b in L[i+1:]:
            c=bin(adj[a]&adj[b]).count('1')
            if c and adj[a]>>b&1: tri+=c
            c4+=c*(c-1)//2
    if tri: bad.append(f'{tri//3} triangles')
    if c4: bad.append(f'{c4//2} 4-cycles')
    N={v:[u for u in V if adj[v]>>u&1] for v in V}; g=10**9
    for s in V:
        d={s:0};p={s:None};q=deque([s])
        while q:
            u=q.popleft()
            for w in N[u]:
                if w not in d: d[w]=d[u]+1;p[w]=u;q.append(w)
                elif p[u]!=w: g=min(g,d[u]+d[w]+1)
    assert (g>=5)==(tri==0 and c4==0),'methods disagree'
    if g<5: bad.append(f'girth {g}')
    deg=sorted(map(len,N.values()))
    return bad,g,deg
def selftest():
    P=[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]
    HS=[(5*h+j,5*h+(j+1)%5) for h in range(5) for j in range(5)]+[(25+5*i+j,25+5*i+(j+2)%5) for i in range(5) for j in range(5)]
    HS+=[(5*h+j,25+5*i+(h*i+j)%5) for h in range(5) for i in range(5) for j in range(5)]
    for name,n,m,G in(('Petersen',10,15,P),('Hoffman-Singleton',50,175,HS)):
        b,g,d=check(n,m,G); assert not b and g==5,(name,b); print(name,'ok girth',g,'deg',d[0],d[-1])
        assert check(n,m,G[:-1])[0]; assert check(n,m,G+[G[0][::-1]])[0]; assert check(n,m,G[:-1]+[(3,3)])[0]
        assert check(n+1,m,G)[0]; S={frozenset(e) for e in G}
        k=0
        for a in range(n):
            for c in range(a+1,n):
                if frozenset((a,c)) not in S: k+=1; assert any('cycle' in x for x in check(n,m+1,G+[(a,c)])[0])
                if k>300: break
            if k>300: break
        print('  dropped, duplicated, loop, wrong n all rejected;',k,'added edges all rejected')
    assert '1 triangles' in check(3,3,[(0,1),(1,2),(0,2)])[0]; assert '1 4-cycles' in check(4,4,[(0,1),(1,2),(2,3),(3,0)])[0]
    assert '9 4-cycles' in check(6,9,[(i,j+3) for i in range(3) for j in range(3)])[0]; print('C3, C4, K33 counts ok')
if sys.argv[1]=='--selftest': selftest()
else:
    ok=t=0
    for f in sorted(os.listdir(sys.argv[1]),key=lambda f:[int(x) for x in re.findall(r'\d+',f)]):
        m=re.fullmatch(r'n(\d+)_e(\d+)\.txt',f)
        if not m: continue
        n,e=map(int,m.groups()); t+=1; b,g,d=check(n,e,parse(os.path.join(sys.argv[1],f)))
        ok+=not b; print(n,e,'VALID' if not b else b,'girth',g,'mindeg',d[0],'maxdeg',d[-1])
    print(ok,'valid of',t)
