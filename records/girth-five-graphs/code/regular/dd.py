# def-runner: python3 dd.py n k secs count T0 T1 seedbase : start from generated or best-deficit graphs
import os,sys,subprocess,random
from concurrent.futures import ThreadPoolExecutor
n,k,secs,cnt,T0,T1,sb=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]),sys.argv[5],sys.argv[6],int(sys.argv[7])
c=[]
for d in ("pool","bdr","ms","fz","rg"):
    for f in os.listdir(d):
        if not f.startswith(f"{n}_") :continue
        if d=="rg" and (f.split("_")[1]!=str(k) or "_d" not in f):continue
        g=[0]*n
        for l in open(f"{d}/{f}"):
            a,b=map(int,l.split());g[a]+=1;g[b]+=1
        c.append((sum(max(0,k-x) for x in g),-sum(g)//2,f"{d}/{f}"))
c.sort();print(n,k,"starts",[(x[0],-x[1]) for x in c[:6]])
def run(i):
    f=c[i%min(len(c),max(3,cnt//2))][2]
    return subprocess.run(["./def",f,str(n),str(k),str(sb+i),secs,"rg",T0,T1],capture_output=True,text=True).stdout.strip()
with ThreadPoolExecutor(4) as ex:
    for o in ex.map(run,range(cnt)):print(o)
