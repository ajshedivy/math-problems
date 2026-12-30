import os,sys,subprocess,random,time
wid=int(sys.argv[1]);end=time.time()+float(sys.argv[2]);J=[tuple(map(int,x.split(":"))) for x in sys.argv[3].split(",")];q=sys.argv[4] if len(sys.argv)>4 else "11";random.seed(wid*7919+int(time.time()))
def lst(n,k):return sorted((int(f.split("_")[3]),f) for f in os.listdir("rg") if f.startswith(f"X_{n}_{k}_"))
while time.time()<end:
    n,k=random.choice(J)
    if any(f.startswith(f"REG_{n}_{k}_") for f in os.listdir("rg")):J.remove((n,k));print("done",n,k,flush=True);
    if not J:break
    s=random.randrange(10**7,10**9);X=lst(n,k)
    if X and random.random()<.3:
        P=[x for x in X if x[0]<=max(X[0][0]+2,X[min(5,len(X)-1)][0])];f="rg/"+random.choice(P)[1];p=[random.choice([.1,.14,.18,.22]),.07,random.choice([.1,.2,.3]),random.choice([.3,.4,.5])];tag="re "+f
        o=subprocess.run(["./ex",f,str(n),str(k),str(s),"40","rg"]+[str(x) for x in p],capture_output=True,text=True).stdout.strip()
    else:
        p=[random.choice([.4,.5,.6]),.08,random.choice([.02,.05]),random.choice([.3,.4,.6])];tag="new"
        g=f"bd/w{wid}";d=subprocess.run(["env","MG="+random.choice("23"),"./desr",q,str(n),str(s),str(random.choice([3,8])*10**6),g,"5","0",q,q,str(k),random.choice(["0.5","1","1.5"])],capture_output=True,text=True).stdout.split()
        open(g+".all","w").write(open(g).read()+open(g+".in").read());tag+=" p"+d[d.index("proxy")+1]
        o=subprocess.run(["./exf",g+".all",str(n),str(k),str(s),"45","rg"]+[str(x) for x in p]+[g,"0.5"],capture_output=True,text=True).stdout.strip()
    print(tag,p,o,flush=True)
    for v,f in lst(n,k)[60:]:
        try:os.remove("rg/"+f)
        except:pass
