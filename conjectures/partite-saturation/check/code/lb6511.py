"""No (6,5,11)-good graph: own CNFs, cadical proof checked by drat-trim. argv: sizes"""
from ind import *;import subprocess,os
def parts(N,k,mx):
    if k==0:
        if N==0: yield ()
        return
    for a in range(min(N-k+1,mx),0,-1):
        for p in parts(N-a,k-1,a): yield (a,)+p
for sz in parts(11,6,11):
    _,x,F,c=cnf(6,5,sz)
    f='/tmp/c'+''.join(map(str,sz))
    if [] in F: print(sz,'trivially impossible');continue
    open(f+'.cnf','w').write(f'p cnf {c} {len(F)}\n'+''.join(' '.join(map(str,C))+' 0\n' for C in F))
    a=subprocess.run(['cadical','-q',f+'.cnf',f+'.drat'],capture_output=True,text=True).returncode
    d=subprocess.run([os.path.expanduser('~/w/drat-trim/drat-trim'),f+'.cnf',f+'.drat'],capture_output=True,text=True).stdout if a==20 else ''
    print(sz,{10:'SAT',20:'UNSAT'}[a],'proof verified' if 's VERIFIED' in d else 'NOT VERIFIED',flush=True)
