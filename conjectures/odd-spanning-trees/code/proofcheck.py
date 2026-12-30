# Executes the case analysis of Lemma A (and the r=2 nonadjacent case of Lemma B) on sampled graphs:
# in each case only the tree templates used in the proof may be used; asserts a valid odd spanning tree or a listed exception.
import random,sys,itertools,time
from collections import Counter
n=int(sys.argv[1]);T=float(sys.argv[2]);random.seed(int(sys.argv[3]));s=n-2
cnt=Counter()
def ore(G):
    return all(v in G[u] or len(G[u])+len(G[v])>=n-2 for u in range(n) for v in range(u))
def reach(G,a,cut=None):
    q=[a];S={a}
    for u in q:
        for v in G[u]:
            if v not in S and {u,v}!=cut: S.add(v);q.append(v)
    return S
def gen():
    t=random.random();a=random.randrange(1,n);p=random.random()*.3
    G=[set() for _ in range(n)]
    for i in range(n):
        for j in range(i):
            same=(i<a)==(j<a)
            e=(same or random.random()<p*random.random()) if t<.4 else ((not same) or random.random()<p) if t<.8 else random.random()<.5+p*1.6
            if e:G[i].add(j);G[j].add(i)
    if not ore(G):return None
    E=[(i,j) for i in range(n) for j in G[i] if j<i];random.shuffle(E)
    k=random.choice([len(E),len(E)//2,0,len(E)//4])
    for i,j in E[:k]:
        G[i].discard(j);G[j].discard(i)
        if len(G[i])+len(G[j])<n-2 or not ore(G):G[i].add(j);G[j].add(i)
    return G if len(reach(G,0))==n else None
def exc(G):
    c={0:0};q=[0];b=True
    for u in q:
        for v in G[u]:
            if v not in c:c[v]=1-c[u];q.append(v)
            elif c[v]==c[u]:b=False
    if b and sum(c.values())%2==0:return 'bip'
    for u in range(n):
        for v in G[u]:
            if v<u:
                R=reach(G,u,{u,v})
                if v not in R and len(R)%2==0:return 'bridge'
def valid(G,E):
    assert len(E)==n-1
    H=[set() for _ in range(n)]
    for u,v in E:
        assert v in G[u];H[u].add(v);H[v].add(u)
    assert len(reach(H,0))==n and all(len(h)%2 for h in H);return True
def star(G,x,y,X,Y,par,Z):
    # double star with overrides par[v]=parent; other Z paired under common nbrs in X|Y
    P={v:x for v in X};P.update({v:y for v in Y});P.update(par)
    rest=[z for z in Z if z not in par];assert len(rest)%2==0
    for i in range(0,len(rest),2):
        c=G[rest[i]]&G[rest[i+1]]&(X|Y);
        if not c:return False
        h=min(c);P[rest[i]]=P[rest[i+1]]=h
    return valid(G,[(x,y)]+list(P.items()))
def lemA(G,x,y):
    X=G[x]-{y};Y=G[y]-{x}
    if len(X)<len(Y):x,y,X,Y=y,x,Y,X
    S=set(range(n))-{x,y};Z=S-X-Y;sx,sy,z_=len(X),len(Y),len(Z);D=X|Y
    dS={u:len(G[u]&S) for u in S}
    if sx==1 and sy==0:return 'exc'
    if sx==1:
        a,=X;b,=Y;O=S-{a,b}
        if b in G[a]:
            for f in [None]+sorted(O):
                P={x:a,y:b,b:a};
                for u in O:P[u]=a if a in G[u] else b
                if f is not None:
                    if not(a in G[f] and b in G[f]):continue
                    P[f]=b
                if sum(P[u]==a for u in O)%2:return valid(G,list(P.items())) and 'A1'
        else:
            for c in O&G[a]&G[b]:
                for p in (O-{c})&G[a]:
                    for q in (O-{c,p})&G[b]:
                        L=O-{c,p,q}
                        if L<=G[c]:return valid(G,[(x,a),(y,b),(a,c),(b,c),(p,a),(q,b)]+[(l,c) for l in L]) and 'A1b'
        assert 0,'A1'
    def thm24():  # S+aa' must satisfy Thm 2.4 without exception
        assert min(dS.values())>=s//2
        assert not all(d==s//2 for d in dS.values()) or not all(not(G[u]&G[v]&S) for u in S for v in G[u]&S)
    if sy==0:thm24();return 'A2'
    if sy==1:
        q,=Y
        if not G[q]&S:return 'exc'
        def fin(a,b,par,O):
            for f in [None]+sorted(O):
                P={y:x,a:x,b:x};P.update(par);ok=True
                for u in O:
                    if a in G[u]:P[u]=a
                    elif b in G[u]:P[u]=b
                    else:ok=False
                if not ok:return False
                if f is not None:
                    if not(a in G[f] and b in G[f]):continue
                    P[f]=b
                if sum(P[u]==a for u in O)%2==0:return valid(G,list(P.items()))
            return False
        if G[q]&X:
            for a in G[q]&X:
                for b in X-{a}:
                    O=S-{a,b}
                    bad=[u for u in O-{q} if not G[u]&{a,b}];assert len(bad)<=2
                    if not bad and fin(a,b,{},O):return 'A3-0'
                    if len(bad)==1:
                        for h in (O-{q})&G[bad[0]]:
                            for c in (O-{q,h,bad[0]})&G[h]:
                                if fin(a,b,{bad[0]:h,c:h},O-{bad[0],c}):return 'A3-1'
                    if len(bad)==2:
                        for h in (O-{q})&G[bad[0]]&G[bad[1]]:
                            if fin(a,b,{bad[0]:h,bad[1]:h},O-set(bad)):return 'A3-2'
        else:
            for p in G[q]&Z:
                for a in X:
                    for b in X-{a}:
                        for e in G[p]&(S-{a,b,q,p}):
                            if fin(a,b,{q:p,e:p},S-{a,b,q,e}):return 'A3-Z'
        assert 0,'A3'
    if sx<=s//2-2:thm24();return 'A4'
    if sx==sy and z_==2:assert min(map(len,G))>=n//2-1;return 'thm22'
    if exc(G):return 'exc'
    st=lambda par:star(G,x,y,X,Y,par,Z)
    if sx%2==0 and sy%2==0:assert st({});return 'B-ee'
    if sx%2 and sy%2:
        for u in D:
            for p in (G[u]&X):
                for q in G[u]&Y:
                    assert st({p:u,q:u});return 'B-oo-A'
        assert z_>0,'oo0'
        for z in Z:
            for w in Z-{z}:
                for u in G[z]&G[w]&D:
                    for p in G[z]&X-{u}:
                        for q in G[z]&Y-{u}:
                            assert st({z:u,w:u,p:z,q:z});return 'B-oo-B'
        for a in X:
            for b in G[a]&Y:
                for z in Z&G[a]:
                    for w in Z&G[z]:
                        for p in X&G[z]-{a}:
                            assert st({b:a,z:a,w:z,p:z});return 'B-oo-C'
        assert 0,'oo'
    P,E=(X,Y) if sx%2 else (Y,X)
    for z in Z:
        for u in G[z]&D:
            for p in G[u]&P:
                assert st({z:u,p:u});return 'B-eo-A'
    if P is X:
        for a in X:
            for z in Z&G[a]:
                for b1 in Y&G[a]:
                    for p in X&G[z]-{a}:
                        for b0 in Y&G[z]-{b1}:assert st({z:a,b1:a,b0:z,p:z});return 'B-X1'
                for z2 in Z&G[a]&G[z] if False else Z&G[a]-{z}:
                    for z3 in Z&G[z]-{z2}:
                        for p in X&G[z]-{a}:assert st({z:a,z2:a,z3:z,p:z});return 'B-X2'
        for b in Y:
            for b2 in Y&G[b]:
                for a in X&G[b]:
                    for p in X&G[b]-{a}:
                        for z in Z&G[a]:assert st({z:a,b:a,b2:b,p:b});return 'B-X3'
    else:
        for z in Z:
            for u in X&G[z]:
                for p in X&G[u]:
                    for q in Y&G[z]:
                        for p2 in X&G[z]-{u,p}:assert st({z:u,p:u,q:z,p2:z});return 'B-Y1'
            for q1 in Y&G[z]:
                for u in X&G[z]:
                    for p in X&G[q1]-{u}:
                        for q2 in Y&G[z]-{q1}:assert st({z:q1,p:q1,q2:z,u:z});return 'B-Y2'
    assert 0,'eo'
def lemB2(G,x,y):
    for x,y in ((x,y),(y,x)):
        X,Y=G[x],G[y]
        for a in X:
            for b in G[a]&Y:
                base={v:x for v in X};base.update({v:y for v in Y});
                def go(par):
                    P=dict(base);P.update(par);return valid(G,[(a,b)]+list(P.items()))
                if len(X)%2==0:
                    for p in G[a]&X:
                        for q in G[b]&Y:assert go({p:a,q:b});return 'C-ee'
                else:
                    for p in G[a]&X:
                        for c in G[b]&X-{a,p}:assert go({p:a,c:b});return 'C-oo1'
                    for b2 in G[a]&Y-{b}:
                        for q in G[b]&Y-{b2}:assert go({b2:a,q:b});return 'C-oo2'
    assert 0,'B2'
t0=time.time()
while time.time()-t0<T:
    G=gen()
    if not G:continue
    tri=True
    for x in range(n):
        for y in G[x]:
            if y<x and not G[x]&G[y]:
                tri=False
                r=lemA(G,x,y);cnt[r]+=1
                if r=='exc':assert exc(G)
    if tri:
        cnt['alltri']+=1
        for x in range(n):
            for y in range(x):
                if y not in G[x] and not G[x]&G[y] and len(G[x])+len(G[y])==s:cnt[lemB2(G,x,y)]+=1
print(n,dict(cnt))
