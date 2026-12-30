import os,sys,subprocess,random,time
wid=int(sys.argv[1]);end=time.time()+float(sys.argv[2]);n,k=200,12;random.seed(wid*71+int(time.time()));g=f"bd/lg{wid}"
while time.time()<end and not any(f.startswith("REG_200_12_") for f in os.listdir("rg")):
    p=sorted(os.listdir("evf200"),key=lambda f:float(f.split("_")[0]))[:8];f=random.choice(p)
    # rebuild start graph from the saved kept set without changing it
    subprocess.run(["./desr","11","200","1","0",g,"5","0","11","11","12",".6"],env=dict(os.environ,START="evf200/"+f),capture_output=True)
    open(g+".all","w").write(open(g).read()+open(g+".in").read());T=random.choice([".4",".5",".6"]);ff=random.choice([".3",".5",".7"])
    o=subprocess.run(["./exf",g+".all","200","12",str(random.randrange(10**9)),"150","rg",T,".07",".03",".4",g,ff],capture_output=True,text=True).stdout.split()
    print(f,T,ff,o[o.index("best")+1],flush=True)
