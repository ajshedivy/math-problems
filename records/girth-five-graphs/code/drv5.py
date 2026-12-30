# plane of order q held fixed (all, or minus a few vertices) + extra free vertices; frozen search, release, spread
import random,subprocess,os,sys,time
from table import R
wid=int(sys.argv[1]);end=time.time()+float(sys.argv[2]);sp=[tuple(map(int,x.split(":"))) for x in sys.argv[3].split(",")];random.seed(wid*7919+int(time.time()))
def best(n):return max([int(f.split("_")[1]) for f in os.listdir("pool") if f.startswith(f"{n}_")] or [0])
def run(*a):return subprocess.run([str(x) for x in a],capture_output=True,text=True).stdout.split()
def drop(n,e,t):
    p=f"pool/{n}_{e}_{t}.txt"
    if os.path.exists(p):os.remove(p)
while time.time()<end:
    q,lo,hi=random.choice(sp);n=random.randint(lo,hi);s=random.randrange(10**8,10**9);full=2*q*q;k=random.choice([0,0,0,1,2,3]);n0=min(full,n)-k;f=f"bd/k{wid}.txt"
    if n0<full:
        X={7:(8,6),8:(10,8),9:(12,10)}[q];run("./bdel4",q,q,q,n0,s,4*10**6,f,X[0]-random.random()*.6,X[1])
    else:f=f"biaf_{q}.txt"
    o=run("./refF",f,n0,n,s,30,random.choice([.003,.01,.03]),"fz","f")
    if not o:continue
    e=int(o[1]);g=f"fz/{n}_{e}_F{s}.txt";bb=best(n)
    if e<bb-5:print(n,e,"-",e-R[n],"k",k,flush=True);os.remove(g);continue
    x=run("./ref",g,n,n,s,30,random.choice([.001,.003,.01]),"pool");e2=int(x[1]);print(n,e,e2,e2-R[n],e2-bb,"k",k,flush=True)
    if e2>=bb-1:
        for m in (n-1,n+1):
            o=run("./ref",f"pool/{n}_{e2}_ref{s}.txt",n,m,s+m,25,.003,"pool")
            if int(o[1])<best(m):drop(m,o[1],f"ref{s+m}")
    if e2<best(n):drop(n,e2,f"ref{s}")
    os.remove(g)
