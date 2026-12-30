#!/usr/bin/env python3
"""Target slices for multiplication in GF(4)[x]/(m) (m irreducible of degree n over GF(4)) -> mu_4(n).
GF(4) = {0,1,2=w,3=w^2}, addition = XOR."""
import sys, itertools
MUL=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
def pmod(a,m):
    a=a[:]; d=len(m)-1
    for i in range(len(a)-1,d-1,-1):
        c=a[i]
        if c:
            for j in range(d+1): a[i-d+j]^=MUL[c][m[j]]
    return (a+[0]*d)[:d]
def irreducible(m):
    d=len(m)-1
    for e in range(1,d//2+1):
        for q in itertools.product(range(4),repeat=e):
            if pmod(m,list(q)+[1])==[0]*e: return False
    return True
def find(n):
    for c in itertools.product(range(4),repeat=n):
        m=list(c)+[1]
        if m[0] and irreducible(m): return m
if __name__=="__main__":
    n=int(sys.argv[1]); mode=sys.argv[2] if len(sys.argv)>2 else "field"
    if mode=="field":
        m=find(n); pw=[pmod([0]*e+[1],m) for e in range(2*n-1)]; K=n
        sl=[[[pw[i+j][k] for j in range(n)] for i in range(n)] for k in range(K)]
    else:  # full polynomial product
        K=2*n-1; sl=[[[1 if i+j==k else 0 for j in range(n)] for i in range(n)] for k in range(K)]
        m=None
    print(K,n); print(" ".join(str(sl[k][i][j]) for k in range(K) for i in range(n) for j in range(n)))
    sys.stderr.write(f"modulus {m}\n")
