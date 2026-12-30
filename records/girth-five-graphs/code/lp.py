# long polish of top graphs for orders near the bar
import os,random,subprocess,sys,time
from table import R
wid,secs,lo,hi=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]);end=time.time()+secs;random.seed(wid+time.time())
while time.time()<end:
    P={}
    for f in os.listdir("pool"):
        n,e=map(int,f.split("_")[:2])
        if lo<=n<=hi:P.setdefault(n,[]).append((e,f))
    n=random.choice([n for n in P if n in R]);m=max(P[n])[0];src=n
    if random.random()<.4:
        src=n+random.choice([-1,1,2]);
        if src not in P:continue
    ms=max(P[src])[0];f=random.choice([f for e,f in P[src] if e>=ms-(random.random()<.3)]);s=random.randrange(10**9)
    o=subprocess.run(["./ref","pool/"+f,str(src),str(n),str(s),sys.argv[5] if len(sys.argv)>5 else "45",str(random.choice([.0005,.003,.01,.03])),"pool"],capture_output=True,text=True).stdout.split()
    if not o:continue
    e=int(o[1]);g=f"pool/{n}_{e}_ref{s}.txt"
    if e<m and os.path.exists(g):os.remove(g)
    if e>m:print(n,e,e-R[n],"from",src,flush=True)
