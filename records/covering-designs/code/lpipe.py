#!/usr/bin/env python3
"""Bandit driver: worker processes pick the cell with the lowest score, run explore -> refine -> polish."""
import os,sys,json,re,glob,subprocess,time,fcntl,random,shutil
H='work/';OUT='out/constructions/lottery/'
wid=int(sys.argv[1]);END=float(sys.argv[2]);os.makedirs(H+'lp',exist_ok=True);os.chdir(H+'lp')
random.seed(wid*77+int(time.time()))
class DB:
    def __enter__(s):
        s.l=open(H+'ldb.lock','w');fcntl.flock(s.l,fcntl.LOCK_EX)
        s.d=json.load(open(H+'ldb.json')) if os.path.exists(H+'ldb.json') else {};return s.d
    def __exit__(s,*a):
        json.dump(s.d,open(H+'ldb.tmp','w'));os.replace(H+'ldb.tmp',H+'ldb.json');s.l.close()
def best(): return json.load(open(H+'lbest.json'))
def scan(fn):
    r=[]
    for l in open(fn):
        m=re.match(r'(\d+) rec (\d+).*\|G\|=(\d+).*gseed (\d+)',l)
        if m and 'sub of' not in l: r.append([int(m[1]),int(m[3]),int(m[4])])
    return r
def run(c,to):
    try: subprocess.run(c,stdout=open('w%d.log'%wid,'w'),stderr=subprocess.STDOUT,timeout=to)
    except subprocess.TimeoutExpired: pass
def nblk(f): return sum(1 for l in open(f) if l.strip()) if os.path.exists(f) else 10**9
def note(key,f,how,rec):
    n=nblk(f); v,k,t,m_=key.split(',')
    r=subprocess.run(['python3',H+'lverify.py',v,k,t,m_,f],capture_output=True,text=True)
    if r.returncode or 'VALID' not in r.stdout or 'INVALID' in r.stdout: print('BADCOVER',key,f,r.stdout,r.stderr[-200:],flush=True);return
    if n<rec:
        g=OUT+'L_%s_%s_%s_%s_%d.txt'%(v,k,t,m_,n);
        if os.path.exists(g): return
        shutil.copyfile(f,g);print(time.strftime('%H:%M'),'BEAT',key,n,'<',rec,how,flush=True)
lims={};seen={}
for l in open(H+'lcells.txt'):
    a=l.split();lims[','.join(a[:4])]=(a[5],a[6])
while time.time()<END:
    B=best()
    with DB() as d:
        for f in glob.glob(H+'lsweep/*.log'):
            n=os.path.basename(f).split('_');key=','.join(n[:4]);mt=os.path.getmtime(f)
            if key not in B or seen.get(f)==mt: continue
            seen[f]=mt; g=scan(f)
            if not g: continue
            e=d.setdefault(key,{'g':[],'cur':10**9,'file':None,'n':0,'busy':0,'done':[]})
            have={tuple(x) for x in e['g']}; new=[x for x in g if tuple(x) not in have]
            if new:
                m=min(x[0] for x in new); old=min([x[0] for x in e['g']]+[10**9])
                if m<old and e['n']: e['n']=max(0,min(e['n'],3)-2)
                e['g']+=new; e['cur']=min(e['cur'],m)
        bs=None
        for key,e in d.items():
            if e['busy']>time.time(): continue
            rec=B[key][0]; r=e['cur']/rec; s=(-1 if e['n']==0 and r<1.015 else 0)+(r-1)*(0.12 if r<1 else 1)+0.005*e['n']+(0.008 if rec<150 else 0)+(0.004 if r==1 and e['n']>2 else 0)+random.random()*0.002
            if bs is None or s<bs[0]: bs=(s,key)
        key=bs[1];e=d[key];e['busy']=time.time()+1500;n=e['n'];e['n']+=1;e=json.loads(json.dumps(e))
    v,k,t,m_=key.split(',');os.environ['MM']=m_;rec=B[key][0];lo,hi=lims.get(key,(str(max(4,rec//150)),str(max(30,min(6000,rec//3)))));pre='%s_%s_%s_%s_w%d'%(v,k,t,m_,wid);sd=str(int(time.time())%1000000+(4000000000000 if random.random()<.7 else 0))
    how='';res=None
    if n%3==1: # explore more groups
        run([H+'lot',v,k,t,str(rec),'60',sd,'4','12',pre+'k',lo,hi,'150000'],160);new=scan('w%d.log'%wid);how='km'
        with DB() as d: d[key]['g']+=new
        e['g']+=new; res=None
    gs=sorted(e['g']);todo=[x for x in gs if x[2] not in e['done']]
    if todo and not (n%3==2 and e['file']):
        g=todo[0]; f=pre+'r'
        if os.path.exists(f+'.txt'):os.remove(f+'.txt')
        big=rec>1500; run([H+'lotrefb',v,k,t,str(rec),'200' if big else '90',sd,'12' if big else '8','45' if big else '20',f,'2','20000','2000000000',str(g[2]),'200000'],420)
        res=f+'.txt';how+=' ref g%d'%g[2]
        with DB() as d: d[key]['done'].append(g[2])
    elif e['file']: res=e['file'];how+=' re-polish'
    if res and os.path.exists(res) and nblk(res)<rec*1.05 and int(k)<=16:
        o=pre+'p.txt'
        if os.path.exists(o):os.remove(o)
        run([H+'lpol',v,k,t,m_,res,o,'150' if nblk(res)<rec*1.004 else '100',str(random.randrange(1,10**6))],420)
        if nblk(o)<=nblk(res):res=o;how+=' pol'
    with DB() as d:
        x=d[key];x['busy']=0;m=nblk(res) if res else 10**9
        if m<x['cur'] or x['file'] is None and m<10**9:
            if m<=x['cur']:
                keep=H+'lp/best_%s_%s_%s_%s.txt'%(v,k,t,m_);shutil.copyfile(res,keep);x['cur']=m;x['file']=keep
    if m<10**9: print(time.strftime('%H:%M'),key,m,'vs',rec,'%.4f'%(m/rec),how,flush=True)
    if m<rec: note(key,res,how,rec)
