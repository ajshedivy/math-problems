from embed import *
P=lambda s:[frozenset(map(int,x.split())) for x in s.split(',')]
H=P("1 2 3,3 4 5,5 6 7,7 8 9,9 10 1,1 6 11,5 12 10,2 12 8,8 4 11")
def rep(n,E):print(n,"points",len(set().union(*E)),"edges",len(E),"linear",linear(E),"C3",bool(contains(E,tri(3))),"P5",bool(contains(E,path(5,3))),"P4' (x5)",bool(contains(E,pend(4,4))),"P4'' (x3)",bool(contains(E,pend(4,2))))
rep("paper H*",H)
mine=P("0 1 2,0 3 4,0 5 6,1 7 8,2 9 10,3 7 11,5 7 9,4 8 10,6 10 11")
print("same system as the one my r=3 search found:",contains(H,mine) is not None)
rep("paper H'",P("1 2 3,3 4 5,5 6 7,7 8 1,2 6 9,4 8 9"))
from itertools import combinations
S=list(combinations(range(6),2))
rep("GQ(2,2)",[frozenset(t) for t in combinations(S,3) if len(set(sum(t,())))==6])
