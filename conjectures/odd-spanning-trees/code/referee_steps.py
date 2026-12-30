# Referee's step checker: follows the written proof, making every "any/choose" at random and asserting every claimed fact.
import random,sys,time
from collections import Counter
n=int(sys.argv[1]);T=float(sys.argv[2]);R=random.Random(int(sys.argv[3]));s=n-2;C=Counter()
pick=lambda A:R.choice(sorted(A))
def ore(G):return all(v in G[u] or len(G[u])+len(G[v])>=s for u in range(n) for v in range(u))
def comp(G,a,cut=()):
    S={a};q=[a]
    for u in q:
        for v in G[u]:
            if v not in S and {u,v}!=set(cut):S.add(v);q.append(v)
    return S
def graph():
    A=R.randrange(1,n);t=R.random();p=R.random()*.35;G=[set() for _ in range(n)]
    for i in range(n):
        for j in range(i):
            sm=(i<A)==(j<A)
            if (sm or R.random()<p*.4) if t<.4 else (not sm or R.random()<p) if t<.8 else R.random()<.5+p:G[i].add(j);G[j].add(i)
    if not ore(G):return
    E=[(i,j) for i in range(n) for j in G[i] if j<i];R.shuffle(E)
    for i,j in E[:R.choice([0,len(E)//3,len(E),len(E)])]:
        G[i].remove(j);G[j].remove(i)
        if not ore(G):G[i].add(j);G[j].add(i)
    return G if len(comp(G,0))==n else None
def ok(G,E):
    H=[set() for _ in range(n)]
    for u,v in E:
        assert v in G[u];H[u].add(v);H[v].add(u)
    assert len(E)==n-1 and len(comp(H,0))==n and all(len(h)%2 for h in H)
def bridge(G,x,y,side):
    K=comp(G,x,(x,y));assert y not in K and len(K)%2==0;assert side in(K,set(range(n))-K);return 'bridge'
def bip(G,A):
    assert len(A)%2==0
    for u in range(n):
        for v in G[u]:assert (u in A)!=(v in A)
    return 'bip'
def A(G,x,y):
    X=G[x]-{y};Y=G[y]-{x}
    if len(X)<len(Y):x,y,X,Y=y,x,Y,X
    S=set(range(n))-{x,y};Z=S-X-Y;sx,sy,ze=len(X),len(Y),len(Z);D=X|Y;NS=[G[u]&S for u in range(n)]
    m=lambda u:s-1-len(NS[u])
    for u in S:assert m(u)<=(sy+1 if u in X else sx+1 if u in Y else sy)
    def split(a,b,par,O):
        flex=[u for u in O if a in G[u] and b in G[u]];assert flex and len(O)%2==0
        P=dict(par);f=pick(flex)
        for u in O:assert G[u]&{a,b};P[u]=a if a in G[u] else b
        P[f]=a
        if sum(P[u]==a for u in O)%2:P[f]=b
        ok(G,list(P.items()))
    if sy==0:
        if sx==1:return bridge(G,x,min(X),{x,y})
        assert max(map(m,S))<=1;return 'sy0'
    if sx==1:
        a,=X;b,=Y;O=S-{a,b}
        if b in G[a]:
            F=[u for u in O if a in G[u] and b in G[u]];assert len(F)>=2;f=pick(F);P={x:a,y:b,b:a}
            for u in O:assert G[u]&{a,b};P[u]=a if a in G[u] else b
            P[f]=a
            if sum(P[u]==a for u in O)%2==0:P[f]=b
            ok(G,list(P.items()));return '11adj'
        c=pick(O&G[a]&G[b]);M=S-{c}-G[c];assert len(M)<=1
        p=M.pop() if M else pick(O&G[a]-{c});q=pick(O&G[b]-{c,p})
        ok(G,[(x,a),(y,b),(a,c),(b,c),(p,a),(q,b)]+[(l,c) for l in O-{c,p,q}]);return '11non'
    if sy==1:
        q,=Y
        if not NS[q]:return bridge(G,x,y,{y,q})
        if NS[q]&X:
            a=pick(NS[q]&X);b=pick(X-{a});O=S-{a,b};B=[u for u in O-{q} if not G[u]&{a,b}];assert len(B)<=2
            base={y:x,a:x,b:x}
            def fin(par,Q):
                Q=set(Q);G2=[g for g in G];P=dict(base);P.update(par);P[q]=a;Q.discard(q)
                fl=[u for u in Q if a in G[u] and b in G[u]];assert fl;f=pick(fl)
                for u in Q:assert G[u]&{a,b};P[u]=a if a in G[u] else b
                P[f]=a
                if sum(P[u]==a for u in Q|{q})%2:P[f]=b
                ok(G,list(P.items()))
            if not B:fin({},O);return 'q-0bad'
            if len(B)==1:
                c=B[0];assert S-{a,b,c}<=G[c];W=O-{q,c};h=pick(W);c2=pick(W&G[h]);fin({c:h,c2:h},O-{c,c2});return 'q-1bad'
            h=pick(O-{q}-set(B));fin({B[0]:h,B[1]:h},O-set(B));return 'q-2bad'
        p=pick(NS[q]);assert p in Z;a,b=R.sample(sorted(X),2);e=pick(NS[p]-{a,b,q})
        split(a,b,{y:x,a:x,b:x,q:p,e:p},S-{a,b,q,e});return 'q-Z'
    if sx<=s/2-2:
        assert max(map(m,S))<=s/2-1 and ze>=4 and max(map(m,Z))<=s/2-2;return 'mid'
    for u in S:assert len(NS[u])>=ze+(sx-2 if u in X else sy-2 if u in Y else sx-1)
    if sx==sy:
        assert ze in(0,2)
        if ze:assert min(map(len,G))>=n//2-1;return 'T2.2'
    def st(par):
        P={v:x for v in X};P.update({v:y for v in Y});P.update(par);r=[z for z in Z if z not in par];R.shuffle(r);assert len(r)%2==0
        for i in range(0,len(r),2):h=pick(G[r[i]]&G[r[i+1]]&D);P[r[i]]=P[r[i+1]]=h
        ok(G,[(x,y)]+list(P.items()))
    if sx%2==0==sy%2:st({});return 'ee'
    if sx%2 and sy%2:
        W=[u for u in D if G[u]&X and G[u]&Y]
        if W:u=pick(W);st({pick(G[u]&X):u,pick(G[u]&Y):u});return 'oo1'
        if ze==0:
            I={a for a in X if G[a]&X};J={b for b in Y if G[b]&Y}
            if not I and not J:return bip(G,X|{y})
            if I:assert I==X;return bridge(G,x,y,X|{x})
            assert J==Y;return bridge(G,x,y,X|{x})
        W=[z for z in Z if G[z]&Y]
        if W:
            z=pick(W);q=pick(G[z]&Y);w=pick(Z-{z});u=pick(G[z]&G[w]&D-{q});p=pick(G[z]&X-{u});st({z:u,w:u,p:z,q:z});return 'oo2'
        for z in Z:assert G[z]&D==X and Z-{z}<=G[z]
        W=[a for a in X if G[a]&Y]
        if W:a=pick(W);b=pick(G[a]&Y);z,w=R.sample(sorted(Z),2);st({b:a,z:a,w:z,pick(X-{a}):z});return 'oo3'
        return bridge(G,x,y,Y|{y})
    P=X if sx%2 else Y;U={u for u in D if G[u]&Z};assert len(U)>=sx
    W=[u for u in U if G[u]&P]
    if W:u=pick(W);st({pick(G[u]&Z):u,pick(G[u]&P):u});return 'eo1'
    if P is X:
        assert sy==sx-1 and X<=U and len(U&Y)<=1
        for a in X:assert not G[a]&X and len((Y|Z)-G[a])<=1
        if U&Y:
            b0,=U&Y;z=pick(G[b0]&Z);a=pick(X);st({z:a,pick(Y-{b0}):a,b0:z,pick(X-{a}):z});return 'X-b0'
        if ze>=3:a=pick(X);z=R.sample(sorted(Z),3);st({z[0]:a,z[1]:a,z[2]:z[0],pick(X-{a}):z[0]});return 'X-z3'
        E=[(b,c) for b in Y for c in G[b]&Y]
        if not E:return bip(G,X|{y})
        b,c=pick(E)
        if len(G[b]&X)<2:b,c=c,b
        a,p=R.sample(sorted(G[b]&X),2);st({min(Z):a,b:a,c:b,p:b});return 'X-z1'
    if Y-U:
        assert ze==1 and len(U)==sx
        if not U&Y:return bridge(G,x,y,Y|{y})
        z=min(Z);q=pick(Y&U);u,p2=R.sample(sorted(X&U),2);p=pick(G[u]&X-{p2});st({z:u,p:u,q:z,p2:z});return 'Y-b'
    z=pick([z for z in Z if G[z]&Y]);q=pick(G[z]&Y)
    if len(G[z]&X)>=2:u,p2=R.sample(sorted(G[z]&X),2);p=pick(G[u]&X-{p2});st({z:u,p:u,q:z,p2:z});return 'Y-2'
    u,=G[z]&X;assert sy==sx-1 and Y<=G[z]
    W=[(b,p) for b in Y for p in G[b]&X-{u}];b,p=pick(W);st({z:b,p:b,u:z,pick(Y-{b}):z});return 'Y-1'
def B2(G,x,y):
    X,Y=G[x],G[y];a,b=pick([(a,b) for a in X for b in G[a]&Y])
    def go(par):
        P={v:x for v in X};P.update({v:y for v in Y});P.update(par);ok(G,[(a,b)]+list(P.items()))
    if len(X)%2==0:go({pick(G[a]&X):a,pick(G[b]&Y):b});return 'B-even'
    if not G[a]&G[b]&X:x,y,X,Y,a,b=y,x,Y,X,b,a
    c=pick(G[a]&G[b]&X);W=G[a]&X-{c}
    if W:go({pick(W):a,c:b});return 'B-odd1'
    W=G[c]&X-{a}
    if W:a,c=c,a;go({pick(W):a,c:b});return 'B-odd1s'
    W=[(d,q) for d in G[a]&Y-{b} for q in G[b]&Y-{d}];d,q=pick(W);go({d:a,q:b});return 'B-odd2'
t=time.time()
while time.time()-t<T:
    G=graph()
    if not G:continue
    tri=1
    for x in range(n):
        for y in sorted(G[x]):
            if y<x and not G[x]&G[y]:tri=0;C[A(G,x,y)]+=1
    if tri:
        C['alltri']+=1
        for x in range(n):
            for y in range(x):
                if y not in G[x] and not G[x]&G[y] and len(G[x])+len(G[y])==s:C[B2(G,x,y)]+=1
print(n,dict(C))
