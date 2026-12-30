import sys,subprocess,re
def feas(b,n,D,show=False):
    N0=lambda v: v%b!=0
    cons=[]  # (x, list of N0 elems)
    for s in range(1,n+1):
        if N0(s) and b*b*s<=n: cons.append((b*b*s,((b+1)*s,)))
    for s in range(1,n//b+1):
        if not N0(s): continue
        x=b*s
        if s%(b-1)==0 and N0(s//(b-1)): cons.append((x,(s//(b-1),)))
        if (b*b-1)*s<=n: cons.append((x,((b*b-1)*s,)))
        for d in range(-(n-x),min(D,x)+1):
            if d==0: continue
            if (s-d)%b: continue
            y=x-d; z=(x+s-d)//b
            if y<=0 or z<=0 or y>n or z>n or not N0(z): continue
            cons.append((x,(y,z) if y!=z else (y,)))
    xs=sorted(set(c[0] for c in cons)|set(b*s for s in range(1,n//b+1) if N0(s))|set(b*b*s for s in range(1,n//b//b+1) if N0(s)))
    L=['min: 0;']
    byx={}; byv={}
    for i,(x,S) in enumerate(cons):
        byx.setdefault(x,[]).append(i)
        for v in S: byv.setdefault(v,[]).append(i)
    for x in xs:
        if x not in byx: return False
        L.append(' + '.join('y%d'%i for i in byx[x])+' = 1;')
    for v,l in byv.items(): L.append(' + '.join('y%d'%i for i in l)+' <= 1;')
    open('/tmp/a.lp','w').write('\n'.join(L)+'\n')
    out=subprocess.run(['lp_solve','-S1','/tmp/a.lp'],capture_output=True,text=True)
    return 'infeasible' not in (out.stdout+out.stderr).lower()
b=int(sys.argv[1])
for D in map(int,sys.argv[3:]):
    bad=[n for n in range(b,int(sys.argv[2])+1) if not feas(b,n,D)]
    print('b',b,'D',D,'infeasible n:',bad[:10],len(bad),flush=True)
