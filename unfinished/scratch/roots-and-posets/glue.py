import sys,time,random
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from check_edge import mul
T=time.time();H=[list(map(int,l.split())) for l in open('hs.txt')];random.seed(1);print(len(H))
from functools import lru_cache
def base(D):
    # polys prod_{i<D}(t+D-j-i), j=0..D by sliding: P_{j+1}=P_j*(t-j)/(t+D-j)
    p=[1]
    for i in range(1,D+1):p=mul(p,[i,1])
    B=[p]
    for j in range(D):
        # divide by (t+D-j), multiply by (t-j)
        a=D-j;q=[0]*D;c=0
        for i in range(D,0,-1):c=p[i]-a*c;q[i-1]=c
        assert p[0]==a*q[0];p=mul(q,[-j,1]);B.append(p)
    return B
BB={};n=0;bad=0
while time.time()-T<90:
    h=[1];
    g=random.choice(H);target=random.choice([20,30,45,60])
    mix=random.random()<.5
    while len(h)-1<target: h=mul(h,g if not mix else random.choice(H))
    D=len(h)-1
    if D not in BB:BB[D]=base(D)
    E=[0]*(D+1)
    for w,p in zip(h,BB[D]):
        for i,x in enumerate(p):E[i]+=w*x
    n+=1
    if min(E)<=0:bad+=1;print('NEG D',D,g,mix,[i for i,x in enumerate(E) if x<=0][:9],flush=True)
    if bad>5:break
print(n,bad)
