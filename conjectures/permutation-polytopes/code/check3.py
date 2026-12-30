# codimension formulas for density 1/3, 1/2 at more (s,t), direct from representatives
import itertools
from check1 import rank
import numpy as np
for s,t in [(2,2),(5,2),(4,3),(3,4),(6,2)]:
    P=[(x,y) for x in itertools.product(range(2),repeat=s) for y in itertools.product(range(3),repeat=t)]
    B=np.array([[1]*len(P)]+[[x[i] for x,y in P] for i in range(s)]+[[int(y[j]==b) for x,y in P] for j in range(t) for b in(1,2)]+[[x[i]*(y[j]==b) for x,y in P] for i in range(s) for j in range(t) for b in(1,2)])
    c=lambda f:rank(B)-rank(B[:,[k for k,(x,y) in enumerate(P) if f(x,y)]])
    T={'y=b':lambda x,y:y[0]==0,'x=a,y!=b':lambda x,y:x[0]==0 and y[0]!=0,'y=b(x)':lambda x,y:y[0]==x[0],'I two y':lambda x,y:y[x[0]]==0,
       "I' two x":lambda x,y:(y[0]==0 and x[0]==0) or (y[0]==1 and x[1]==0),
       '1/2 x=a':lambda x,y:x[0]==0,"1/2 (1,2) same nested":lambda x,y:y[0]==0 or (x[0]==0 and y[0]==1),"1/2 (1,2) compl":lambda x,y:(y[0]==0)==(x[0]==0),
       "1/2 two y":lambda x,y:(y[0]==0) if x[0]==0 else y[1]!=0,"1/2 I'(1,1,1) two x":lambda x,y:x[0]==0 if y[0]<2 else x[1]==0,"1/2 I' (2,1,0)":lambda x,y:y[0]==0 or (y[0]==1 and x[1]==0)}
    print(s,t,{k:c(f) for k,f in T.items()},flush=True)
