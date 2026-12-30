import sys,subprocess
from heg import cons,val
def lpval(b,n,full=False):
    U=[v for v in range(1,n+1) if full or val(b,v)<=2]; Us=set(U)
    lines=['max: '+' + '.join('x%d'%v for v in U)+';']
    for c in cons(b,n):
        if all(v in Us for v in c): lines.append(' + '.join('x%d'%v for v in c)+' <= %d;'%(len(c)-1))
    for v in U: lines.append('x%d <= 1;'%v)
    open('/tmp/h.lp','w').write('\n'.join(lines)+'\n')
    out=subprocess.run(['lp_solve','-S3','/tmp/h.lp'],capture_output=True,text=True).stdout
    for l in out.splitlines():
        if l.startswith('Value of objective function'): return float(l.split(':')[1])
if __name__=="__main__":
 for b in map(int,sys.argv[2:]):
     res=[]
     for n in range(10,int(sys.argv[1])+1,10):
         v=lpval(b,n); t=n-n//b; res.append((n,round(v,3),t))
     print(b,[r for r in res if r[1]>r[2]+1e-6][:6], 'all', res[-3:])
