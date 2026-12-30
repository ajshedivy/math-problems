# 1109.0191: Conj 3.7 count via exact elementary vectors; Conj 2.9 by exhaustive face test on small instances
import itertools
from math import lcm,gcd,ceil
def bonds(b,c):
    n=0;V=[(0,i) for i in range(b)]+[(1,j) for j in range(c)]
    def conn(S):
        a=sum(s==0 for s,_ in S);return len(S)==1 or (0<a<len(S))
    for m in range(1,2**(b+c-1)):
        S=[V[i] for i in range(b+c) if m>>i&1];T=[v for i,v in enumerate(V) if not m>>i&1]
        n+=conn(S) and conn(T)
    return n
for b,c,t in ((3,5,211),(3,7,797),(5,7,3839),(5,9,15373)):
    f=b*c+2*bonds(b,c);assert f==t==(2**b-2)*(2**c-2)+2*b+2*c+b*c;print('P(2,%d,%d) facets'%(b,c),f,'= Table 1')
cnt=0
for t in (3,4,5,6):
    for L in itertools.combinations_with_replacement([2,3,5,6,10,15,30],t):
        d=lcm(*L)
        for l in range(1,t):
            s=-(-t//(l+1))
            if all(lcm(*I)==d for I in itertools.combinations(L,s)):
                # smallest face of S lies in {h: every residue of h occurs in S}; must equal S. S contains 0 wlog
                if d>30 or l>3: continue
                for S in itertools.combinations(range(1,d),l):
                    S=(0,)+S;assert not any(all(any((h-x)%m==0 for x in S) for m in L) for h in range(d) if h not in S)
                cnt+=1
print('Conj 2.9 instances checked',cnt)
