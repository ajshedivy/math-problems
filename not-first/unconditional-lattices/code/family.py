# checks the two ingredients of the general construction, for given d and partitions A_i|B_i
import itertools,sys
from check import Lat
def Mposet(d,A):
    els=['0']
    def cross(S): 
        for r in range(1,len(S)+1):
            for T in itertools.combinations(sorted(S),r):
                for e in itertools.product((1,-1),repeat=r): yield frozenset(zip(T,e))
    for i in range(1,d+1):
        B=set(range(1,d+1))-{i}-set(A[i])
        for e in (1,-1):
            els+=[(i,e,0,a) for a in cross(A[i])]+[(i,e,1,frozenset())]+[(i,e,2,b) for b in cross(B)]
    def lt(x,y):
        if x=='0': return y!='0'
        if y=='0' or x[:2]!=y[:2]: return False
        return x[2]<y[2] or (x[2]==y[2] and x[3]<y[3])
    def act(j,x):
        if x=='0': return x
        i,e,k,a=x
        return (i,-e if i==j else e,k,frozenset((c,-s if c==j else s) for c,s in a))
    def rk(x):
        if x=='0': return 0
        return len(x[3])+(0 if x[2]==0 else len(A[x[0]])+(x[2]==1)+ (1 if x[2]==2 else 0))
    return els,lt,act,rk
def build(els,lt,act=None,d=0):
    E=els+['1']; ix={e:i for i,e in enumerate(E)}
    f=lambda i,j: (E[j]=='1' and E[i]!='1') or (E[i]!='1' and E[j]!='1' and lt(E[i],E[j]))
    return Lat(len(E),f,[[ix[e if e=='1' else act(j,e)] for e in E] for j in range(1,d+1)])
for d,A in ((3,{1:{2},2:{3},3:{1}}),(4,{1:{2},2:{3},3:{1},4:{1}}),(5,{1:{2},2:{3},3:{1},4:{1,2},5:{1,2}})):
    els,lt,act,rk=Mposet(d,A); M=build(els,lt,act,d)
    print('d',d,'|M|',M.N,'lattice',M.check_lattice(),'uncond',M.check_uncond())
    sup={frozenset(i+1 for i in M.supp(x)) for x in range(M.N)}
    print(' missing:',[''.join(map(str,I)) for r in range(1,d+1) for I in itertools.combinations(range(1,d+1),r) if frozenset(I) not in sup],flush=True)
    if d<=4:
        q=2
        Z=[frozenset(zip(c,v)) for r in range(d+1) for c in itertools.combinations(range(d),r) for v in itertools.product(range(q),repeat=r)]
        P=[(f,z) for f in els for z in Z if rk(f)+len(z)<=d]
        L=build(P,lambda x,y: x!=y and (x[0]==y[0] or lt(x[0],y[0])) and x[1]<=y[1])
        print(' truncated product, 2-point classes: size',L.N,'lattice',L.check_lattice(),'rank',L.graded_rank(range(L.N)),flush=True)
        if d==3 or len(sys.argv)>1: print(' CM mod 3',L.check_CM(3),flush=True)
