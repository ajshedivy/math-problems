"""Brute-force lattice points of t*P_G by closure: all integral x that are half-integral edge combinations."""
def count(n,E,t):
    S={tuple([0]*n)}
    for _ in range(2*t):
        S={tuple(v+(i==a or i==b) for i,v in enumerate(x)) for x in S for a,b in E}
    return sum(all(v%2==0 for v in x) for x in S)
