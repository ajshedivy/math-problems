import sys;sys.path.insert(0,'.')
from embed import *
from itertools import combinations
S=list(combinations(range(6),2))
GQ=[frozenset(t) for t in combinations(S,3) if len(set(sum(t,())))==6]
print("GQ(2,2): points",len(set().union(*GQ)),"edges",len(GQ),"linear",linear(GQ))
print(" C3:",contains(GQ,tri(3)) is not None)
for k in range(1,7): print(" P%d:"%k,contains(GQ,path(k,3)) is not None)
# P4 on x1..x9 = labels 0..8; pendant edge at each possible point, so a misprinted P4' or P4'' is covered too
for at in range(9): print(" P4 + pendant at x%d:"%(at+1),contains(GQ,pend(4,at)) is not None)
for r in range(3,8):
    G=[frozenset((i,j) for j in range(r)) for i in range(r)]+[frozenset((i,j) for i in range(r)) for j in range(r)]
    print("grid r",r,"n",r*r,"e",len(G),"linear",linear(G),"C3",contains(G,tri(r)) is not None,*["P%d %s"%(k,contains(G,path(k,r)) is not None) for k in (3,4,5)],
      "bound 3n/(3r-5)=%.3f"%(3*r*r/(3*r-5)),"n>=5r-4",r*r>=5*r-4,"beats",len(G)*(3*r-5)>3*r*r)
# positive controls
print("control: P5 in P6",contains(path(6,3),path(5,3)) is not None,"P5 in P4",contains(path(4,3),path(5,3)) is not None,"C3 in C3",contains(tri(3),tri(3)) is not None)
