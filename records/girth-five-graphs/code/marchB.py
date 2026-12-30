# march.py start end secs : at each n run 4 refs from top graphs at n-step (and 2 steps back), keep best
import sys,os,random,subprocess
from concurrent.futures import ThreadPoolExecutor
from table import R
a,b,secs=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3];W=int(sys.argv[4]) if len(sys.argv)>4 else 4
st=1 if b>a else -1
def top(n,k):return sorted([(int(f.split("_")[1]),f) for f in os.listdir("poolB") if f.startswith(f"{n}_")],reverse=True)[:k]
n=a
while n!=b:
    n+=st;c=[(n-st,x) for x in top(n-st,4)]+[(n-2*st,x) for x in top(n-2*st,1)]+[(n,x) for x in top(n,2)]
    old=(top(n,1) or [(0,)])[0][0]
    c.sort(key=lambda z:-(z[1][0]-R.get(z[0],0)));c=c[:5]
    def run(i):
        s,(e,f)=c[0] if i==0 else random.choice(c)
        o=subprocess.run(["./ref","poolB/"+f,str(s),str(n),str(random.randrange(10**9)),secs,str(random.choice([.0003,.001,.003,.01])),"poolB"],capture_output=True,text=True).stdout.split()
        return int(o[1]) if o else 0
    with ThreadPoolExecutor(W) as ex:r=list(ex.map(run,range(W)))
    for e,f in top(n,99)[25:]:os.remove("poolB/"+f)
    print(n,max(r),f"{max(r)-R.get(n,0):+d}",r,"old",old,flush=True)
