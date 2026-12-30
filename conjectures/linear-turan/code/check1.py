# Exact checker 1: direct backtracking on edge sequences from the paper's definitions
from itertools import combinations, permutations
def linear(E): return all(len(a&b)<=1 for a,b in combinations(E,2))
def tri(E):
    return any(len(a&b)==1 and len(b&c)==1 and len(a&c)==1 and not(a&b&c) for a,b,c in combinations(E,3))
def path(E,k):
    def ext(P):
        if len(P)==k: return P
        for e in E:
            if e in P: continue
            if len(e&P[-1])==1 and all(not(e&f) for f in P[:-1]):
                q=ext(P+[e])
                if q: return q
    for e in E:
        q=ext([e])
        if q: return q
def spider(E): # P4'' : e1,e2,e5 share x3 ; e2,e3,e4 continue the path
    for x in set().union(*E):
        S=[e for e in E if x in e]
        for e2 in S:
            for e1,e5 in combinations([e for e in S if e!=e2],2):
                for e3 in E:
                    if len(e3&e2)==1 and x not in e3 and not e3&e1 and not e3&e5:
                        for e4 in E:
                            if e4!=e3 and len(e4&e3)==1 and not e4&(e1|e2|e5): return e1,e2,e3,e4,e5
def grid(r): return [frozenset((i,j) for j in range(r)) for i in range(r)]+[frozenset((i,j) for i in range(r)) for j in range(r)]
def gq():
    P=[frozenset(p) for p in combinations(range(6),2)]
    return [frozenset(t) for t in combinations(P,3) if len(t[0]|t[1]|t[2])==6]
if __name__=="__main__":
    for r in range(3,9):
        G=grid(r);n=r*r
        print("grid",r,"n",n,"e",len(G),"bound",3*n/(3*r-5),"n>=5r-4",n>=5*r-4,"linear",linear(G),"C3",tri(G),"P4",bool(path(G,4)),"P5",bool(path(G,5)), "beats",len(G)*(3*r-5)>3*n)
    Q=gq();print("GQ",len(set().union(*Q)),len(Q),"linear",linear(Q),"C3",tri(Q),"P4''",spider(Q),"P5",bool(path(Q,5)),"sizes",{len(e) for e in Q})
    # positive controls
    e=lambda s:frozenset(s)
    print("controls",bool(spider([e((1,2,3)),e((3,4,5)),e((5,6,7)),e((7,8,9)),e((3,10,11))])),bool(path([e((2*i,2*i+1,2*i+2)) for i in range(5)],5)),tri([e((1,2,3)),e((3,4,5)),e((5,6,1))]))
