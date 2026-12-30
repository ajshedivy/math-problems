"""Write punctured / shortened versions of a GF(3) generator matrix. Usage:
derive.py G.txt puncture j out.txt | derive.py G.txt shorten j out.txt   (j 0-based)
Shortening at j: the subcode of words that are 0 at j, with column j deleted."""
import sys
rows=[[int(c) for c in l.strip()] for l in open(sys.argv[1]) if l.strip()]
op,j,out=sys.argv[2],int(sys.argv[3]),sys.argv[4]
if op=='shorten':
    p=next(i for i,r in enumerate(rows) if r[j])
    piv=rows[p]; inv=piv[j]   # inverse of a in GF(3) is a
    piv=[(x*inv)%3 for x in piv]
    rows=[[(a-r[j]*b)%3 for a,b in zip(r,piv)] for i,r in enumerate(rows) if i!=p]
rows=[r[:j]+r[j+1:] for r in rows]
open(out,'w').write(''.join(''.join(map(str,r))+'\n' for r in rows))
