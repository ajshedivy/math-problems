import subprocess,random,sys,os,time
from math import gcd
from concurrent.futures import ThreadPoolExecutor
from table import R
W,total,secs,mlo,mhi=int(sys.argv[1]),float(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
random.seed(os.getpid());t0=time.time();G=[]
for m in range(mlo,mhi):
    seen=set()
    for r in range(1,m):
        if gcd(r,m)>1:continue
        S=frozenset(pow(r,i,m) for i in range(m))
        if S in seen or len(S)>12:continue
        seen.add(S);G.append((str(m),r,len(S)))
for q in(8,9,16,25,27,49,4,3,5):
    for t in range(1,q):
        if (q-1)%t==0 and t<=12 and mlo<=q<mhi:G.append((f"{q}E",t,t))
jobs=[]
for ms,r,od in G:
    m=int(ms.strip("E"))
    if od<2:continue
    for n in range(max(80,2*m),204):
        f=n%m
        if f==0 or f==1 or f==od or f==od+1 or f<=3 or (od>1 and f<=2*od+1 and f%od<=1):jobs.append((n,ms,r,f))
print(len(jobs),flush=True);st={}
def go(_):
    if time.time()-t0>total:return
    j=random.choice(jobs)
    if random.random()<.6 and len(st)>100:
        j=min(random.sample(list(st),min(len(st),60)),key=lambda j:-st[j]+random.random()*6)
    n,ms,r,f=j;s=random.randrange(10**8);T=random.choice(["0.4","0.25","0.15"])
    o=subprocess.run(["./sym",str(n),ms,str(r),str(f),str(s),str(secs),T,"0.05","outf"],capture_output=True,text=True).stdout.split()
    if not o:return
    b=int(o[1]);d=b-R[n];fn=f"outf/{n}_{b}_m{ms}r{r}f{f}s{s}.txt"
    if d<st.get(j,-10**9)+1 or d<-60:os.remove(fn)
    st[j]=max(st.get(j,-10**9),d)
    if d>=-15:print(n,b,f"{d:+d}",ms,r,f,flush=True)
with ThreadPoolExecutor(W) as e:list(e.map(go,range(int(total/secs*W)+100)))
b={}
for j,d in st.items():
    if d>b.get(j[0],(-99,))[0]:b[j[0]]=(d,)+j[1:]
print("BEST",b)
