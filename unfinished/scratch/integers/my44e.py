from rado import *
import sys,time
t=time.time()
for k in range(int(sys.argv[1]),int(sys.argv[2])):
    e=(k+1)*(k+2)//2
    v=rado((k,k+1,k+2),e+5)
    print(k,e,v,'' if v==e else '***',round(time.time()-t),flush=True)
