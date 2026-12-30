import subprocess,sys,random,os,time,shutil
from concurrent.futures import ThreadPoolExecutor
from table import R
from check import check
import threading
lo,hi,secs,total=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4])
W=int(sys.argv[5]) if len(sys.argv)>5 else 4
random.seed(os.getpid())
D="pool"; os.makedirs(D,exist_ok=True); lock=threading.Lock()
P={n:[] for n in range(1,260)}
def scan(d):
    for f in os.listdir(d):
        p=f.split("_");P[int(p[0])].append((int(p[1]),d+"/"+f))
scan(D);scan("out");scan("outf")
for n in P:P[n]=sorted(P[n],reverse=True)[:25]
t0=time.time();last=time.time()
def val(n):return P[n][0][0] if P[n] else 0
cnt={}
def one(_):
    if time.time()-t0>total:return
    with lock:
        global last
        if time.time()-last>60:
            last=time.time();kn={x[1] for v in P.values() for x in v}
            for f in os.listdir(D):
                if D+'/'+f not in kn:
                    p=f.split('_');P[int(p[0])].append((int(p[1]),D+'/'+f))
            for q in P:P[q]=sorted(P[q],reverse=True)[:25]
        ss=[x for x in P if P[x] and lo-3<=x<hi+3]
        import math
        dfc=lambda x:P[x][0][0]-R.get(x,P[x][0][0]+5)
        w=[math.exp(max(-20,min(dfc(x),10))/6)/(1+cnt.get(x,0))**.5 for x in ss]
        s=random.choices(ss,w)[0];cnt[s]=cnt.get(s,0)+1
        n=s+random.choice([-2,-1,-1,-1,0,0,1,1,1,2]);n=max(lo,min(hi-1,n))
        c=[(s,random.choice(P[s][:12] if random.random()<.5 else P[s][:3]))]
    if not c:return
    s,(e,fn)=random.choice(c)
    seed=random.randrange(10**9)
    p2=10**random.uniform(-3.7,-1.8)
    o=subprocess.run(["./ref",fn,str(s),str(n),str(seed),str(secs),str(p2),D],capture_output=True,text=True).stdout.split()
    if not o:print("fail",fn,flush=True);return
    b=int(o[1]);f=f"{D}/{n}_{b}_ref{seed}.txt"
    with lock:
        old=val(n)
        if b>old:
            check(f,n,b)
            print(f"{int(time.time()-t0)}s n={n} {b} ({b-R[n]:+d}) from {s}:{e} p2={p2:.5f}",flush=True)
        P[n].append((b,f));P[n].sort(key=lambda x:(-x[0],random.random()))
        for x in P[n][25:]:
            if x[1].startswith(D) and os.path.exists(x[1]):os.remove(x[1])
        P[n]=P[n][:25]
with ThreadPoolExecutor(W) as ex:list(ex.map(one,range(int(total/secs*W)+50)))
print(" ".join(f"{n}:{val(n)-R[n]:+d}" for n in range(lo,hi)))
