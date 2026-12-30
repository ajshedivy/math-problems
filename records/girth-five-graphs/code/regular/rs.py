# screened starts: many degree-balanced plane deletions, short frozen anneal, keep best third for a longer run, refine leaders
import os,sys,subprocess,random,time
wid=int(sys.argv[1]);end=time.time()+float(sys.argv[2]);n,k=map(int,sys.argv[3].split(":"));random.seed(wid*7919+int(time.time()));SC=int(sys.argv[4]) if len(sys.argv)>4 else 10
def R(*a,env=None):return subprocess.run([str(x) for x in a],capture_output=True,text=True,env=env).stdout.split()
def lst():return sorted((int(f.split("_")[3]),f) for f in os.listdir("rg") if f.startswith(f"X_{n}_{k}_"))
os.makedirs("sc",exist_ok=True)
def best(o):return int(o[o.index("best")+1])
while time.time()<end and not any(f.startswith(f"REG_{n}_{k}_") for f in os.listdir("rg")):
    c=[]
    for i in range(SC):
        s=random.randrange(10**7,10**9);g=f"bd/s{wid}_{i}";mg=random.choice(["8","10","12","15","20"]);d=R("./desr",11,n,s,random.choice([1500000,3000000]),g,5,0,11,11,k,random.choice([.3,.6,1,1.5]),env=dict(os.environ,MG=mg))
        open(g+".all","w").write(open(g).read()+open(g+".in").read())
        o=R("./exf",g+".all",n,k,s,6,"sc",.45,.12,.05,.4,g,1);c.append((best(o),i,mg,d[d.index("proxy")+1]))
        for f in os.listdir("sc"):
            if f.endswith(f"_{s}.txt"):os.remove("sc/"+f)
    c.sort();r=[]
    for b,i,mg,p in [c[0]]*2+[c[1]]:
        s=random.randrange(10**7,10**9);g=f"bd/s{wid}_{i}";o=R("./exf",g+".all",n,k,s,60,"rg",random.choice([.4,.45,.5]),random.choice([.07,.09]),.04,random.choice([.3,.4]),g,random.choice([.3,.5]));r.append((b,best(o),"mg"+mg));best(o)<=2 and os.system(f"cp {g}.all sc/good_{n}_{best(o)}_{s}.all; cp {g} sc/good_{n}_{best(o)}_{s}.pl")
    X=lst()
    if False:
        f=random.choice([x for x in X if x[0]<=X[0][0]+(random.random()<.3)*2])[1];o=R("./ex","rg/"+f,n,k,random.randrange(10**9),40,"rg",random.choice([.14,.18,.22,.26,.3]),.07,.1,.4);r.append((f,best(o)))
    print([x[0] for x in c],r,flush=True)
    for v,f in lst()[60:]:
        try:os.remove("rg/"+f)
        except:pass
