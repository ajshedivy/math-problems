import subprocess,sys,random
from concurrent.futures import ThreadPoolExecutor
from table import R
lo,hi,secs,mlo,mhi,seed=map(int,sys.argv[1:7])
jobs=[(n,m,n%m) for n in range(lo,hi) for m in range(mlo,mhi) if n%m<=3 or n%m==m//1-0]
random.seed(seed);random.shuffle(jobs)
def go(j):
    n,m,f=j
    o=subprocess.run(["./sym",str(n),str(m),"1",str(f),str(seed),str(secs),"0.3","0.1","out"],capture_output=True,text=True).stdout.split()
    b=int(o[1]);print(n,m,f,b,b-R[n],"***" if b>R[n] else "",flush=True)
print(len(jobs),flush=True)
with ThreadPoolExecutor(4) as e:list(e.map(go,jobs))
