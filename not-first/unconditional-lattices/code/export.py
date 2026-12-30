import sys,importlib
m=importlib.import_module(sys.argv[1]); 
N=len(m.E); L=m.Lat(N,m.lt,m.perms)
with open(sys.argv[2],'w') as f:
    f.write(f"{N} {len(m.perms)}\n")
    for p in m.perms: f.write(' '.join(map(str,p))+'\n')
    cov=[]
    for x in range(N):
        up=L.up[x]&~(1<<x)
        for y in L.bits(up):
            if (L.dn[y]&up)==1<<y: cov.append((x,y))
    f.write(f"{len(cov)}\n"+'\n'.join(f"{a} {b}" for a,b in cov)+'\n')
