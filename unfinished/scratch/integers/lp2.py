from lp import lpval
import sys
for b in (2,3,4,6,7):
    bad=[]
    for n in list(range(5,120))+list(range(120,400,23)):
        v=lpval(b,n); t=n-n//b
        if v>t+1e-6: bad.append((n,v,t))
    print(b,'LP>N0 cases:',bad[:5],len(bad),flush=True)
