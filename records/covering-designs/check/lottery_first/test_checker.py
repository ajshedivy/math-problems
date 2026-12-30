import random,subprocess,sys
from itertools import combinations as c
random.seed(5)
def run(B,*a):
    open('/tmp/x.txt','w').write('\n'.join(' '.join(map(str,b)) for b in B)); return subprocess.run(['./chk','/tmp/x.txt',*map(str,a)],capture_output=True,text=True).stdout.strip()
fano=[[(i+d)%7+1 for d in(0,1,3)] for i in range(7)]
print('Fano 3,2,2',run(fano,7,3,2,2,7))
tur=lambda n,p:[b for q in range(p) for b in c(range(q+1,n+1,p),2)]
print('Turan T(12,4,2)=12 (three cliques)',run(tur(12,3),12,2,2,4,18)); print('one edge less',run(tur(12,3)[1:],12,2,2,4,17))
# Turan (n,4,3), n=9: standard construction, 30 triples
P=[range(1,4),range(4,7),range(7,10)]; T3=[]
for i in range(3): T3+=[list(P[i])]+[[*e,x] for e in c(P[i],2) for x in P[(i+1)%3]]
print('Turan (9,4,3) standard',len(T3),run(T3,9,3,3,4,len(T3)))
bad=0;val=0
for _ in range(400):
    v=random.randint(6,10);k=random.randint(2,5);t=random.randint(1,k);m=random.randint(t,min(v,t+3))
    A=list(c(range(1,v+1),k)); B=random.sample(A,random.randint(1,len(A)))
    ok=all(any(len(set(b)&set(s))>=t for b in B) for s in c(range(1,v+1),m))
    r=run(B,v,k,t,m,len(B)); val+=ok; bad+= r.startswith('VALID')!=ok or 'DISAGREE' in r
print('400 random small designs vs brute force: valid',val,'mismatches',bad)
for n,B,a in(('dup point',[[1,1,2]]+fano,(7,3,2,2,8)),('point 8',[[1,2,8]]+fano,(7,3,2,2,8)),('count',fano,(7,3,2,2,8))): print(n,run(B,*a))
