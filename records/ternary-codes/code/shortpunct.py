# Build generator matrix of the code obtained from a ternary parent code by shortening on S and puncturing on P.
import sys
G=[[int(c) for c in l.strip()] for l in open(sys.argv[1]) if l.strip()]
S=list(map(int,sys.argv[2].split(','))) if sys.argv[2] else []
P=list(map(int,sys.argv[3].split(','))) if sys.argv[3] else []
p=3; k=len(G); n=len(G[0])
# row-reduce G so that the columns S become pivot columns (Gaussian elimination on S columns first)
A=[r[:] for r in G]; piv_rows=[]
r=0
for c in S:
    sel=next((i for i in range(r,k) if A[i][c]%p),None)
    if sel is None: sys.exit("S columns not independent")
    A[r],A[sel]=A[sel],A[r]
    inv=pow(A[r][c],p-2,p); A[r]=[(x*inv)%p for x in A[r]]
    for i in range(k):
        if i!=r and A[i][c]: f=A[i][c]; A[i]=[(x-f*y)%p for x,y in zip(A[i],A[r])]
    r+=1
# rows r..k-1 are zero on S -> the shortened code
keep=[j for j in range(n) if j not in S and j not in P]
out=[''.join(str(A[i][j]) for j in keep) for i in range(r,k)]
open(sys.argv[4],'w').write('\n'.join(out)+'\n')
print("k'",len(out),"n'",len(keep))
