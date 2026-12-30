# evolve deletion patterns by the result of the full (released) anneal; energy = missing degrees + excess
import os,sys,subprocess,random,time,shutil
wid=int(sys.argv[1]);end=time.time()+float(sys.argv[2]);n,k=map(int,sys.argv[3].split(":"));random.seed(wid*7919+int(time.time()));P=f"evf{n}";os.makedirs(P,exist_ok=True)
def R(*a,**e):return subprocess.run([str(x) for x in a],capture_output=True,text=True,env=dict(os.environ,**e)).stdout.split()
def best(o):return int(o[o.index("best")+1])
def pop():return sorted((float(f.split("_")[0]),random.random(),f) for f in os.listdir(P) if f.endswith(".k"))
g=f"bd/e2{n}_{wid}"
def cat():open(g+".all","w").write(open(g).read()+open(g+".in").read())
def full(t):return best(R("./exf",g+".all",n,k,random.randrange(10**9),t,"rg",random.choice([.4,.45,.5]),.08,.04,.4,g,.4))
def screen():
    s=random.randrange(10**7,10**9);b=best(R("./exf",g+".all",n,k,s,5,"sc",.45,.12,.05,.4,g,1))
    for f in os.listdir("sc"):
        if f.endswith(f"_{s}.txt"):
            try:os.remove("sc/"+f)
            except:pass
    return b
while time.time()<end and not any(f.startswith(f"REG_{n}_{k}_") for f in os.listdir("rg")):
    p=pop();s=random.randrange(10**7,10**9);par=None
    if len(p)<8 or random.random()<.15:
        c=[]
        for i in range(10):
            R("./desr",11,n,s+i,1500000,g,5,0,11,11,k,.6,MG=random.choice(["4","6","8","10","15"]));cat();c.append((screen(),i));shutil.copy(g+".k",g+f".k{i}")
        c.sort();src=g+f".k{c[0][1]}";R("./desr",11,n,s,1000000,g,5,0,11,11,k,.6,START=src,NM="1")
    else:
        par=random.choice(p[:6]);R("./desr",11,n,s,1000000,g,5,0,11,11,k,.6,MG=random.choice(["6","10"]),START=f"{P}/{par[2]}",NM=str(random.choice([1,1,2,2,3,4])))
    cat();a=full(35)
    lim=p[11][0] if len(p)>=12 else 99
    m=a
    if a<=lim:m=(a+full(35))/2
    if m<=lim:shutil.copy(g+".k",f"{P}/{m:.1f}_{s}.k")
    for x in pop()[30:]:
        try:os.remove(f"{P}/{x[2]}")
        except:pass
    print(round(end-time.time()),"child" if par else "new",par and par[0],"->",m,flush=True)
    X=sorted((int(f.split("_")[3]),f) for f in os.listdir("rg") if f.startswith(f"X_{n}_{k}_"))
    for v,f in X[80:]:
        try:os.remove("rg/"+f)
        except:pass
