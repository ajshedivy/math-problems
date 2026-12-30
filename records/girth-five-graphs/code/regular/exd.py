# exd.py n k secs count seedbase [tmax] : mixes dense starts and best earlier states
import os,sys,subprocess,random
from concurrent.futures import ThreadPoolExecutor
n,k,secs,cnt,sb=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]),int(sys.argv[5]);random.seed(sb)
def run(i):
    X=sorted((int(f.split("_")[3]),f) for f in os.listdir("rg") if f.startswith(f"X_{n}_{k}_"))
    if X and i%2==0:
        f="rg/"+random.choice([x for x in X if x[0]<=X[0][0]+2][:8])[1];p=(random.choice([.12,.15,.18,.22,.26]),.07,random.choice([.1,.2,.3]),.4)
    else:
        P=[]
        for d in ("pool","bdr","ms"):P+=[(int(f.split("_")[1]),d+"/"+f) for f in os.listdir(d) if f.startswith(f"{n}_")]
        m=max(P)[0];f=random.choice([y for e,y in P if e>=m-4]);p=(random.choice([.35,.5,.7]),.07,.02,random.choice([.3,.4,.6]))
    return f.split("/")[-1]+" "+str(p)+" "+subprocess.run(["./ex",f,str(n),str(k),str(sb+i),secs,"rg"]+[str(x) for x in p],capture_output=True,text=True).stdout.strip()
with ThreadPoolExecutor(4) as ex:
    for o in ex.map(run,range(cnt)):print(o,flush=True)
