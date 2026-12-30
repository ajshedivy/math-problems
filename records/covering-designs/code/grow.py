import glob,subprocess,os
n=lambda f:sum(1 for _ in open(f))
def b(v,k,t):
    fs=[f for p in ('td/%d_%d_%d_%d.*.txt','td/[sq]%d_%d_%d_%d.*.txt','deep/%d_%d_%d_%d*.c*.txt','lsweep/%d_%d_%d_%d_*.txt') for f in glob.glob(p%(v,k,t,t+1)) if os.path.getsize(f)]
    if k==6:fs+=glob.glob('der/c%d_*.txt'%v)
    return min(fs,key=n) if fs else None
for v in range(51,60):
    a,c,d=b(v-1,6,5),b(v-1,5,4),b(v,6,5)
    s=n(a)+n(c)
    if d and s>=n(d):print(v,'keep',n(d),'grow would be',s);continue
    t='der/t.txt';open(t,'w').write(open(a).read()+''.join(l.strip()+' %d\n'%v for l in open(c)))
    os.replace(t,'der/c%d_%d.txt'%(v,s));print(v,s,'from',a,c,flush=True)
