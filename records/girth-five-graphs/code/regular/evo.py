# evolve deletion patterns: score = mean of short frozen anneals; good ones get long runs
import os,sys,subprocess,random,time,shutil
wid=int(sys.argv[1]);end=time.time()+float(sys.argv[2]);n,k=map(int,sys.argv[3].split(":"));random.seed(wid*7919+int(time.time()));P=f"evo{n}";os.makedirs(P,exist_ok=True)
def R(*a,**e):return subprocess.run([str(x) for x in a],capture_output=True,text=True,env=dict(os.environ,**e)).stdout.split()
def best(o):return int(o[o.index("best")+1])
def pop():return sorted((float(f.split("_")[0]),f) for f in os.listdir(P) if f.endswith(".k"))
g=f"bd/ev{n}_{wid}"
def score(secs=5):
    s=random.randrange(10**7,10**9);b=best(R("./exf",g+".all",n,k,s,secs,"sc",.45,.12,.05,.4,g,1))
    for f in os.listdir("sc"):
        if f.endswith(f"_{s}.txt"):
            try:os.remove("sc/"+f)
            except:pass
    return b
while time.time()<end and not any(f.startswith(f"REG_{n}_{k}_") for f in os.listdir("rg")):
    p=pop();s=random.randrange(10**7,10**9);par=None
    if len(p)<12 or random.random()<.12:R("./desr",11,n,s,1500000,g,5,0,11,11,k,.6,MG=random.choice(["8","10","15"]))
    else:
        par=random.choice(p[:8]);R("./desr",11,n,s,1000000,g,5,0,11,11,k,.6,MG="10",START=f"{P}/{par[1]}",NM=str(random.choice([1,1,2,3,5])))
    open(g+".all","w").write(open(g).read()+open(g+".in").read())
    a=score();lim=p[min(len(p)-1,11)][0] if len(p)>=12 else 99
    if a>lim+2:continue
    m=(a+score()+score())/3
    if m>=lim:continue
    shutil.copy(g+".k",f"{P}/{m:.2f}_{s}.k")
    for v,f in pop()[24:]:
        try:os.remove(f"{P}/{f}")
        except:pass
    r=[]
    if m<=(pop()[3][0] if len(p)>8 else 0):
        for _ in range(2):r.append(best(R("./exf",g+".all",n,k,random.randrange(10**9),60,"rg",random.choice([.4,.45,.5]),random.choice([.07,.09]),.04,.4,g,.4)))
    print(round(end-time.time()),"child" if par else "new",par and par[0],"->",round(m,2),r,flush=True)
