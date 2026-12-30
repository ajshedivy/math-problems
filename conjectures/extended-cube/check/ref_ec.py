# exact n=5 is heavy for SAT; test the slicing identity behind the induction exhaustively for n=2, randomly for n=3..5
import itertools,random
def d(u,v): return sum(1 for a,b in zip(u,v) if a!=2 and b!=2 and a!=b)
random.seed(1)
def check(F,n):
    A={c:{v[:-1] for v in F if v[-1]==c} for c in (0,1,2)}
    assert not A[0]&A[1]
    P=A[0]|A[2]; Q=(A[0]&A[2])|A[1]
    assert not (A[0]&A[2])&A[1] and len(P)+len(Q)==len(F)
    for S in (P,Q):
        assert all(d(u,v)!=1 for u in S for v in S)
    assert len(F)<=2**n
c=0
V=list(itertools.product((0,1,2),repeat=2))
for m in range(512):
    F={V[i] for i in range(9) if m>>i&1}
    if all(d(u,v)!=1 for u in F for v in F): check(F,2); c+=1
print("n=2 good families",c)
for n in (3,4,5,6):
    V=list(itertools.product((0,1,2),repeat=n)); mx=0
    for t in range(1500 if n<5 else 150):
        random.shuffle(V); F=[]
        for v in V:
            if all(d(v,u)!=1 for u in F): F.append(v)
        check(set(F),n); mx=max(mx,len(F))
    print(n,"max greedy",mx,"bound",2**n)
