import os
from table import R
b={}
for f in os.listdir("pool"):
    n,e=map(int,f.split("_")[:2]);b[n]=max(b.get(n,0),e)
print(" ".join(f"{n}:{b[n]-R[n]:+d}" for n in sorted(b) if n in R)); print("improved",sum(b[n]>R[n] for n in b if n in R))
