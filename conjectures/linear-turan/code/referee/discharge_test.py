# Tests the referee's citation-free proof of Theorem C: for connected (P5,diamond)-free L, with a triangle and all m(v)>=2, r=max(4,max m):
#  (II) every edge(=vertex of L) carries <=2 points of degree>=3 ; (I) each such point p receives > deg p -2.
import subprocess,random,itertools as I,sys
from fractions import Fraction as Fr
from prime_lib import dec,ok,prime,bits
def cliques(n,A):
    return [set(c) for c in {frozenset(bits(A[v]&A[u]))|{u,v} for v in range(n) for u in bits(A[v]) if u>v}]
def test(n,A):
    cl=cliques(n,A); big=[c for c in cl if len(c)>2]
    if not big: return None
    m=[sum(v in c for c in cl) for v in range(n)]
    if min(m)<2: return None
    q=[sum(v in c for c in big) for v in range(n)]
    out=[]
    for r in (max(4,max(m)),max(4,max(m))+1):
        assert max(q)<=2,("q",n,A)
        slack=min(sum(Fr(r-m[v],q[v]) for v in c)-(len(c)-2) for c in big)
        assert slack>0,("slack",n,A,slack)
        out.append(slack)
    return min(out)
cnt=0;mn=99;prs=[]
for n in range(4,10):
    p=subprocess.Popen(["nauty-geng","-cq",str(n)],stdout=subprocess.PIPE,text=True)
    for s in p.stdout:
        k,A=dec(s.strip())
        if not ok(k,A): continue
        t=test(k,A)
        if t is not None: cnt+=1; mn=min(mn,t)
        if n>=6 and prime(k,A) and any(len(c)>2 for c in cliques(k,A)): prs.append((k,A))
print("exhaustive n<=9 tested",cnt,"min slack",mn,"primes",len(prs))
random.seed(1);c2=0
for k,A in prs:
    big=[c for c in cliques(k,A) if len(c)>2];T=set().union(*big)
    free=[v for v in range(k) if v not in T]
    sizes=list(I.product(range(1,6),repeat=len(free)))
    if len(sizes)>4000: sizes=random.sample(sizes,4000)
    for sz in sizes:
        s=[1]*k
        for v,x in zip(free,sz): s[v]=x
        idx=[(v,i) for v in range(k) for i in range(s[v])]
        B=[sum(1<<j for j,(w,_) in enumerate(idx) if A[v]>>w&1) for v,_ in idx]
        assert ok(len(B),B)
        t=test(len(B),B)
        if t is not None: c2+=1; mn=min(mn,t)
print("blow-ups tested",c2,"min slack",mn)
