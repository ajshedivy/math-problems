# Referee's own construction of Step 1-3 of proof.md.  build.py d mode out ; mode M = Step-1 lattice only, L = full Step-3 lattice
import sys, itertools as it
d=int(sys.argv[1]); mode=sys.argv[2]; out=sys.argv[3]
A={1:{2},2:{3},3:{1}}
for i in range(4,d+1): A[i]=set()
def C(S):
    S=sorted(S); return [frozenset((c,e) for c,e in zip(S,v) if e) for v in it.product((0,1,-1),repeat=len(S)) if any(v)]
M=[('0',)]
for i in range(1,d+1):
    B=set(range(1,d+1))-{i}-A[i]
    for e in (1,-1):
        M+= [('p',i,e,0,a) for a in C(A[i])]+[('p',i,e,1,frozenset())]+[('p',i,e,2,b) for b in C(B)]
def leM(x,y):
    if x[0]=='0': return True
    if y[0]=='0': return False
    return x[1:3]==y[1:3] and (x[3]<y[3] or (x[3]==y[3] and x[4]<=y[4]))
def rkM(x): return 0 if x[0]=='0' else (len(x[4]) if x[3]==0 else len(A[x[1]])+1+(len(x[4]) if x[3]==2 else 0))
def act(j,x):
    if x[0]=='0': return x
    _,i,e,l,a=x
    if i==j: return ('p',i,-e,l,a)
    return ('p',i,e,l,frozenset((c,-s if c==j else s) for c,s in a))
if mode=='M': Z=[()]; 
else: Z=[z for z in it.product(range(-1,2**d),repeat=d)]
sz=lambda z:sum(c>=0 for c in z)
E=[(f,z) for f in M for z in Z if rkM(f)+sz(z)<=d]
N=len(E)+1; ix={q:k for k,q in enumerate(E)}
print(N,file=sys.stderr)
upM={f:[g for g in M if rkM(g)==rkM(f)+1 and leM(f,g)] for f in M}
cov=[]
for (f,z),k in ix.items():
    if rkM(f)+sz(z)==d: cov.append((k,N-1)); continue
    cov+=[(k,ix[g,z]) for g in upM[f]]
    for t in range(len(z)):
        if z[t]<0: cov+=[(k,ix[f,z[:t]+(c,)+z[t+1:]]) for c in range(2**d)]
if mode=='M': cov=[c for c in cov]
with open(out,'w') as F:
    F.write(f"{N} {d}\n")
    for j in range(1,d+1):
        F.write(' '.join(str(ix[act(j,f),tuple(c^(1<<(j-1)) if c>=0 else c for c in z)]) for f,z in E)+f" {N-1}\n")
    F.write(f"{len(cov)}\n"+'\n'.join(f"{a} {b}" for a,b in cov)+'\n')
