import re,sys
n=bad=0
for f in sys.argv[1:]:
  for l in open(f):
    m=re.match(r'p=(\d+) q=(\d+)',l)
    # small.txt is per-process blocks
    if m: P,Q=sorted(map(int,m.groups())); continue
    m=re.match(r' s=(\d+) t=(\d+) formula (-?\d+) anygraph (\d+) free (\d+)',l)
    if m:
      s,t,_,a,b=map(int,m.groups()); d=max(t-s-(Q-P),0); k=min(max(P-t+1,0),d//2)
      v=P*Q-max(P-s+1,0)*max(Q-t+1,0)-k*(d-k); n+=1
      if not(a==b==v): bad+=1; print(P,Q,s,t,a,b,v)
print(n,"cases,",bad,"mismatches")
