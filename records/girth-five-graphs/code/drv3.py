# q lo hi Dlist : structured multi-start, polish, spread
import random,subprocess,os,sys,time
from table import R
wid=int(sys.argv[1]);end=time.time()+float(sys.argv[2]);q=int(sys.argv[3]);ns=list(range(int(sys.argv[4]),int(sys.argv[5])+1));Ds=sys.argv[6].split(",")
random.seed(wid*7919+int(time.time()))
B={}
def best(n):
    return max([int(f.split("_")[1]) for f in os.listdir("pool") if f.startswith(f"{n}_")] or [0])
def run(*a):return subprocess.run([str(x) for x in a],capture_output=True,text=True).stdout.split()
def drop(n,e,t):
    p=f"pool/{n}_{e}_{t}.txt"
    if os.path.exists(p):os.remove(p)
while time.time()<end:
    n=random.choice(ns);s=random.randrange(10**8,10**9);f=f"bd/h{q}_{wid}.txt";D=random.choice(Ds);b=random.choice([0,0,.1,.15,.2,.3])
    d=run("./des2",q,n,s,random.choice([4,8,16])*10**6,f,D,b)
    o=run("./refG",f,n,n,s,3,random.choice([0,.003,.02]),"ms","f",f+".in")
    if not o:continue
    e=int(o[1]);g=f"ms/{n}_{e}_F{s}.txt";bb=best(n)
    print(n,e,e-R[n],e-bb,D,b,d[7],"/".join(d[d.index("sizes")+1:]),flush=True)
    if e>=bb-1 and e>=R[n]-3:
        x=run("./ref",g,n,n,s,20,.003,"pool")
        if int(x[1])<best(n):drop(n,x[1],f"ref{s}")
        for m in (n-1,n+1):
            o=run("./ref",g,n,m,s+m,20,.003,"pool")
            if int(o[1])<best(m):drop(m,o[1],f"ref{s+m}")
    os.remove(g)
