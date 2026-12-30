import sys,itertools
q,a,b,fn=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]
P={8:(2,3,[1,1,0]),9:(3,2,[1,1]),4:(2,2,[1,1]),16:(2,4,[1,1,0,0])}
if q in P:
    p,e,red=P[q]
    dg=lambda x:[x//p**i%p for i in range(e)]; un=lambda d:sum(v*p**i for i,v in enumerate(d))
    add=lambda x,y:un([(s+t)%p for s,t in zip(dg(x),dg(y))])
    def mx(x):
        d=dg(x);h=d[-1];d=[0]+d[:-1];return un([(d[i]+h*red[i])%p for i in range(e)])
    def mul(x,y):
        r=0;z=x
        for c in dg(y):
            for _ in range(c): r=add(r,z)
            z=mx(z)
        return r
else: add=lambda x,y:(x+y)%q; mul=lambda x,y:x*y%q
with open(fn,"w") as f:
    for x in range(a):
        for m in range(b):
            for c in range(q): f.write(f"{x*q+add(mul(m,x),c)} {a*q+m*q+c}\n")
print((a+b)*q)
