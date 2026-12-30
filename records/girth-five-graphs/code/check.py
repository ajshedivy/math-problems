# standalone checker: python3 check.py file n edges -> verifies simple, order, size, no C3/C4 by brute BFS-free pair counting
import sys
from itertools import combinations
def check(fn,n,m):
    E=[tuple(map(int,l.split())) for l in open(fn) if l.strip()]
    assert all(0<=a<n and 0<=b<n and a!=b for a,b in E),"range/loop"
    S={frozenset(e) for e in E}
    assert len(S)==len(E)==m,"count/dup"
    nb={i:set() for i in range(n)}
    for a,b in E: nb[a].add(b); nb[b].add(a)
    seen=set()                       # a pair with two common neighbours is a C4
    for w in range(n):
        for p in combinations(sorted(nb[w]),2):
            assert p not in seen,f"C4 at {p}"
            seen.add(p)
            assert frozenset(p) not in S,f"C3 at {p},{w}"
    return True
if __name__=="__main__":
    print(check(sys.argv[1],int(sys.argv[2]),int(sys.argv[3])))
