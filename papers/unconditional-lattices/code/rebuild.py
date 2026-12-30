# Rebuilds the 1402- and 1210-element lattices from their description in the paper, writes them in the
# input format of refcheck.cpp, and compares them with L1402.txt and L1210.txt (same labelling).
# usage: rebuild.py OUTDIR L1402.txt L1210.txt
import sys, itertools as it
A={1:2,2:3,3:1}; B={1:3,2:1,3:2}; S=(1,-1)
# elements f of M (without top): None, or (i,eps,level,sign), level 0 = A_i, 1 = middle, 2 = B_i
M=[None]+[(i,e,0,u) for i in A for e in S for u in S]+[(i,e,1,0) for i in A for e in S]+[(i,e,2,u) for i in A for e in S for u in S]
T=lambda f: set() if f is None else [{A[f[0]]},{f[0],A[f[0]]},{1,2,3}][f[2]]
V={c:[(e,h) for e in S for h in S] for c in (1,2,3)}; V[4]=[(0,1),(0,-1)]
def Zs(cols):
    for r in range(len(cols)+1):
        for c in it.combinations(cols,r):
            for v in it.product(*(V[k] for k in c)): yield tuple(zip(c,v))
full=[(f,z) for f in M for z in Zs([c for c in (1,2,3,4) if c not in T(f)])]
def deleted(q):
    f,z=q; z=dict(z)
    if f is None:
        return {1,2,3}<=set(z) and z[1][1]==z[2][1]==z[3][1]
    if f[2]!=0 or not {1,2,3}-{A[f[0]]}<=set(z): return False
    i,e=f[:2]
    if i==1: return z[1][0]==e and z[1][1]==z[3][1]
    if i==2: return z[2][0]==-e and z[1][1]!=z[2][1]
    if i==3: return z[3][0]==-e and z[2][1]!=z[3][1]
def leM(f,g): return f is None or (g is not None and f[:2]==g[:2] and (f[2]<g[2] or f==g))
def le(p,q): return leM(p[0],q[0]) and set(p[1])<=set(q[1])
def act(j,q):
    f,z=q
    if f is not None:
        i,e,l,u=f
        if j==i: e=-e
        if (l==0 and j==A[i]) or (l==2 and j==B[i]): u=-u
        f=(i,e,l,u)
    return f,tuple((c,((-e if c==j else e),(-h if j==4 else h))) for c,(e,h) in z)
rk=lambda q: len(T(q[0]))+len(q[1])
def data(E):
    ix={q:k for k,q in enumerate(E)}; n=len(E)
    P=[[ix[act(j,q)] for q in E]+[n] for j in (1,2,3,4)]
    cov={(a,b) for a,p in enumerate(E) for b,q in enumerate(E) if rk(q)==rk(p)+1 and le(p,q)}|{(a,n) for a,p in enumerate(E) if rk(p)==4}
    return n+1,P,cov
def read(fn):
    t=list(map(int,open(fn).read().split())); n,d=t[:2]; t=t[2:]
    P=[t[k*n:(k+1)*n] for k in range(4)]; t=t[4*n:]
    return n,P,set(zip(t[1::2],t[2::2]))
def order_of_files():
    """the labelling used in L1402.txt: middle, lower and upper elements of M in the order of their sign vectors"""
    W=lambda sup:[dict(zip(sup,s)) for s in it.product(S,repeat=len(sup))]
    m=[None]+[(i,v[i],0,v[A[i]]) for i in (1,2) for v in W(sorted((i,A[i])))]+[(3,v[3],0,v[1]) for v in W((1,3))]
    m+=[(i,e,1,0) for i in (1,2,3) for e in S]
    m+=[(1,v[1],2,v[3]) for v in W((1,3))]+[(3,v[3],2,v[2]) for v in W((2,3))]+[(2,v[2],2,v[1]) for v in W((1,2))]
    assert sorted(map(str,m))==sorted(map(str,M))
    return [(f,z) for f in m for z in Zs([c for c in (1,2,3,4) if c not in T(f)])]
out,f1,f2=sys.argv[1:4]
for E,fn in ((full,f1),([q for q in full if not deleted(q)],f2)):
    X=data(E); Y=read(fn); n,P,c=X
    assert len(set(E))==len(E)
    with open(f"{out}/new{n}.txt",'w') as F:
        F.write(f"{n} 4\n"+''.join(' '.join(map(str,p))+'\n' for p in P)+f"{len(c)}\n"+''.join(f"{a} {b}\n" for a,b in sorted(c)))
    ranks=[sum(rk(q)==r for q in E) for r in range(5)]+[1]
    print('elements',n,'covers',len(c),'ranks',ranks,'same sizes as file',(n,len(c))==(Y[0],len(Y[2])),flush=True)
D=[q for q in full if deleted(q)]; print('deleted',len(D),'of rank 3:',sum(rk(q)==3 for q in D),'; upper set:',all(deleted(q) for p in D for q in full if le(p,q)))
O=order_of_files(); assert set(O)==set(full)
print('identical with',f1,':',data(O)==read(f1)); print('identical with',f2,':',data([q for q in O if not deleted(q)])==read(f2))
