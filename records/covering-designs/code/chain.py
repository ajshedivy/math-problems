# combine neighbouring (v,6,5,6) covers: delete a point from v+1, or add a point to v-1 using an own (v-1,5,4,5) cover
import glob,json,os,shutil,subprocess,sys
D='out/constructions/lottery/'
L=json.load(open('lbest.json'));N={}
def n(f):
    if f not in N:N[f]=sum(1 for _ in open(f))
    return N[f]
def own(v,k,t,m):
    q='%d_%d_%d_%d'%(v,k,t,m)
    fs=glob.glob(D+'L_%s_*.txt'%q)+glob.glob('lp/best_%s.txt'%q)+glob.glob('lsweep/%s_*.txt'%q)+(glob.glob('der/c%d_*.txt'%v) if k==6 else [])
    return min(fs,key=n) if fs else None
def cand(v,f,how):
    b=own(v,6,5,6);x=n(f)
    if b and n(b)<=x: os.remove(f);N.pop(f);return
    g='der/c%d_%d.txt'%(v,x);os.replace(f,g);N[g]=x;print(v,x,'was',b and n(b),'listed',L['%d,6,5,6'%v][0],how,flush=True);global ch;ch=True
lo,hi=26,54
for rnd in range(3):
    ch=False
    for v in range(hi-1,lo-1,-1):
        s=own(v+1,6,5,6)
        if not s or n(s)>L['%d,6,5,6'%(v)][0]*1.12:continue
        for p in (v+1,1,v//2):
            f='der/t%d.txt'%v;subprocess.run(['./shrink',str(v+1),s,f,str(p)],stdout=subprocess.DEVNULL,check=True);N.pop(f,0);cand(v,f,'delete point %d of %d'%(p,v+1))
    for v in range(lo+1,hi+1):
        a,b=own(v-1,6,5,6),own(v-1,5,4,5)
        if not a or not b:continue
        c=own(v,6,5,6)
        if c and n(a)+n(b)>n(c)*1.01:continue
        f='der/u.txt'
        with open(f,'w') as o:
            for l in open(a):o.write(l)
            for l in open(b):o.write(l.strip()+' %d\n'%v)
        g='der/t.txt';subprocess.run(['./shrink',str(v),f,g,'0'],stdout=subprocess.DEVNULL,check=True);N.pop(g,0);cand(v,g,'add point')
    if not ch:break
for v in range(lo,hi+1):
    f=own(v,6,5,6);r=L['%d,6,5,6'%v][0]
    if f:print('%d %d %d %.2f%%'%(v,n(f),r,100-100*n(f)/r))
