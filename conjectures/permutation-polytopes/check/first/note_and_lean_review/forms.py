# Does the note's list (I),(I'),(II) equal the exhaustively found set of functions with (*)?
import itertools as it
s,t=5,2
Xs=list(it.product((0,1),repeat=s)); Ys=list(it.product((0,1,2),repeat=t)); X=[(x,y) for x in Xs for y in Ys]
found=set(open("splits_5_2.txt").read().split())
hy=set(); hx=set()
for j in range(t):
    for v in it.product((0,1),repeat=3): hy.add(tuple(v[y[j]] for y in Ys))
for i in range(s):
    for v in it.product((0,1),repeat=2): hx.add(tuple(v[x[i]] for x in Xs))
yi={y:k for k,y in enumerate(Ys)}; xi={x:k for k,x in enumerate(Xs)}
I={"".join(str(h[x[i]][yi[y]]) for x,y in X) for i in range(s) for h in it.product(hy,repeat=2)}
J={"".join(str(h[y[j]][xi[x]]) for x,y in X) for j in range(t) for h in it.product(hx,repeat=3)}
C=set()
for a,b in it.permutations(range(s),2):
  for fa,fb in it.product((0,1),repeat=2):
    for j,k in ((0,1),(1,0)):
      for u in it.product((0,1),repeat=3):
        for v in it.product((0,1),repeat=3):
          def f(x,y):
            p,q=x[a]^fa,x[b]^fb
            return {(0,0):p,(1,0):q,(0,1):1-q,(1,1):1-p}[u[y[j]],v[y[k]]]
          C.add("".join(str(f(x,y)) for x,y in X))
U=(I|J|C)-{"0"*288,"1"*288}
print(len(I),len(J),len(C),"union nonconstant",len(U),"equals enumerated set:",U==found)
