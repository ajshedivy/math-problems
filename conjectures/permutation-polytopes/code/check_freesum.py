# Finite checks for Conjecture 5.6 (construction) and Question 5.5 (demicube)
import itertools
def hnf(rows,m):
    rows=[list(r) for r in rows if any(r)];out=[];
    for c in range(m):
        while True:
            nz=[r for r in rows if r[c]]
            if len(nz)<=1: break
            p=min(nz,key=lambda r:abs(r[c]))
            for r in rows:
                if r is not p and r[c]:
                    q=r[c]//p[c]
                    for j in range(m): r[j]-=q*p[j]
            rows=[r for r in rows if any(r)]
        if nz: p=nz[0]; rows=[r for r in rows if r is not p]; out.append((c,p))
    return out
def member(H,w):
    w=list(w)
    for c,p in H:
        if w[c]%p[c]: return False
        q=w[c]//p[c]
        for j in range(len(w)): w[j]-=q*p[j]
    return not any(w)
def closed(X):   # X = Z-span(X) cap {0,1}^k, i.e. X really is a centrally symmetric face
    k=len(next(iter(X)));H=hnf(X,k);return X=={w for w in itertools.product((0,1),repeat=k) if member(H,w)} and (1,)*k in X
def test(name,X1,X2):
    X1,X2=set(X1),set(X2);assert closed(X1) and closed(X2)
    k,l=len(next(iter(X1))),len(next(iter(X2)))
    p={x:tuple(x[c] for c in range(k) for d in range(l) for s in (0,1)) for x in X1}
    q={y:tuple(y[d] if s==0 else 1-y[d] for c in range(k) for d in range(l) for s in (0,1)) for y in X2}
    V=set(p.values())|set(q.values());N=2*k*l;H=hnf(V,N);D=1
    for c,r in H: D*=abs(r[c])
    M=D*101;HM=hnf([r for _,r in H]+[[M*(i==j) for j in range(N)] for i in range(N)],N)
    got={w for w in itertools.product((0,1),repeat=N) if member(HM,w)}
    print(name,'cycles',N,'of length',M,'| face has',len(got),'vertices, expected',len(X1)+len(X2),'OK' if got==V else 'FAIL');assert got==V
cube=lambda k:list(itertools.product((0,1),repeat=k)); even=lambda k:[w for w in cube(k) if sum(w)%2==0]
oct4=[w for w in cube(4) if w[0]+w[1]+w[2]+w[3]==2]
test('segment+segment',cube(1),cube(1));test('square+cube3',cube(2),cube(3));test('square+cube4',cube(2),cube(4))
test('square+16-cell',cube(2),even(4));test('16-cell+square',even(4),cube(2))
# octahedron as the slice sum=2 of the 4-cube, switched so that 1100 becomes 0000
base=(1,1,0,0);sw={tuple(a^b for a,b in zip(w,base)) for w in oct4};test('octahedron+square',sw,cube(2));test('segment+octahedron',cube(1),sw)
# Question 5.5: even-weight words of length 6
X=even(6);assert closed(set(X))
d=lambda a,b:sum(x!=y for x,y in zip(a,b))
box=lambda a,b:sum(all(z[i] in (a[i],b[i]) for i in range(6)) for z in X)
non={a:[b for b in X if b!=a and box(a,b)>2] for a in X}
seen={X[0]};st=[X[0]]
while st:
    for b in non[st.pop()]:
        if b not in seen: seen.add(b);st.append(b)
print('demicube: vertices',len(X),'non-edge graph connected',len(seen)==32)
F=[x for x in X if d(x,(1,0,0,0,0,0))==1];print('vertices next to an odd word (simplex facet):',len(F))
