# Test of sections 5 and 6 on small F: for every face F' (nonempty, proper) of F, does wedge(F,F') pass the necessary test?
import io,contextlib,itertools
from check_faces import analyse,wedge,faces
sq=[[0,1],[1,2],[2,3],[0,3]]; octa=[[a,b,c] for a in(0,3) for b in(1,4) for c in(2,5)]
prism=[[0,1,2],[3,4,5],[0,1,3,4],[1,2,4,5],[0,2,3,5]]; pyr=[[0,1,2,3],[0,1,4],[1,2,4],[2,3,4],[0,3,4]]
B3=[sorted(set(range(6))-{a,b}) for a in(0,1,2) for b in(3,4,5)]
for name,n,F,d,cap in (('square',4,sq,2,99),('octahedron',6,octa,3,99),('prism',6,prism,3,99),('square pyramid',5,pyr,3,99),('B_3',6,B3,4,3)):
    L=faces(n,[frozenset(f) for f in F]);res={}
    for Fp in sorted(L,key=lambda s:(len(s),sorted(s))):
        if not Fp or len(Fp)==n: continue
        if name=='B_3' and sorted(Fp) not in ([0],[0,1],[0,3],[0,1,3],[0,1,3,4]): continue   # one per symmetry class
        co=frozenset(range(n))-Fp in L
        m,W=wedge(n,F,Fp)
        with contextlib.redirect_stdout(io.StringIO()): ok=bool(analyse('',m,W,d+1))
        res.setdefault((len(Fp),'complement is face' if co else 'complement not face','passes' if ok else 'fails'),[]).append(''.join(map(str,sorted(Fp))))
        assert co or not ok
    print(name)
    for k in sorted(res): print('  ',k,res[k])
