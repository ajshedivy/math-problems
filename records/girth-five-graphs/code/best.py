import os,sys
from table import R
b={}
for f in os.listdir("out"):
    p=f.split("_");n,e=int(p[0]),int(p[1])
    if e>b.get(n,(0,))[0]: b[n]=(e,p[2][:-4])
print(" ".join(f"{n}:{b[n][0]-R[n]}({b[n][1]})" for n in sorted(b)))
