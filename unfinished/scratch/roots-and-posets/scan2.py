import sys;sys.path.insert(0,'.')
from cact import *
import time
def H(h,g,k):
    P=[0]*(k*(len(h)-1)+1)
    for i,c in enumerate(h):P[i*k]=c
    for _ in range(g):P=mul(P,[1]*k)
    return P
