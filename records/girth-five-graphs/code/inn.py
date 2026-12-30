import sys
from collections import Counter
g,kf,q=sys.argv[1],sys.argv[2],int(sys.argv[3])
K=[int(x) for x in open(kf)];E=[tuple(sorted((K[int(a)],K[int(b)]))) for a,b in (l.split() for l in open(g))]
M=2*q*q
C=[(a,b) for a,b in E if a<q*q<=b];I=[(a,b) for a,b in E if not(a<q*q<=b)]
miss={i:[r for r in range(q) if i*q+r not in set(K)] for i in range(2*q)}
print("cross",len(C),"inner",len(I),"between blocks",sum(a//q!=b//q for a,b in I))
for i in range(2*q):
    e=[(a%q,b%q) for a,b in I if a//q==b//q==i];c=Counter(min((a-b)%q,(b-a)%q) for a,b in e)
    ob=sum(1 for a,b in I if a//q!=b//q and i in(a//q,b//q))
    print("PL"[i>=q],i%q,"miss",miss[i],len(e),"out",ob,[c[d] for d in range(1,q//2+1)])
