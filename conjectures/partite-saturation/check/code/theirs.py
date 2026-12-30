"""Check the claimed explicit graphs of PARTITE.md from the text itself / PS.lean masks, with ind.is_good."""
import re
from ind import *
L=open('../../../../lean/PartiteSaturation/PS.lean').read()
for m in re.finditer(r'has_of_check (\d+) (\d+) (\d+) \[([^\]]*)\]\s*\[([^\]]*)\]',L):
    k,q,n=map(int,m.group(1,2,3));M=[int(t) for t in m.group(4).split(',') if t.strip()];P=[int(t) for t in m.group(5).split(',') if t.strip()]
    E=[(a,b) for a in range(n) for b in range(a) if M[a]>>b&1];sym=all((M[a]>>b&1)==(M[b]>>a&1) for a in range(n) for b in range(n))
    print('Lean graph',(k,q+1,n),'conj',4*(q+1)-k-2,sym,is_good(P,E,k,q+1))
non={frozenset(map(int,p.split('-'))) for p in "0-10, 0-13, 1-2, 1-8, 2-8, 3-4, 3-12, 4-7, 5-9, 5-11, 6-9, 6-10, 7-13, 11-12".split(', ')}
P=[i//2 for i in range(14)];print('PARTITE.md (7,6,14)',is_good(P,[p for p in I.combinations(range(14),2) if P[p[0]]!=P[p[1]] and frozenset(p) not in non],7,6))
