from ind import *
for k,r,sz in [(7,5,(2,2,2,1,1,1,1)),(8,6,(3,3,2,1,1,1,1,1)),(7,6,(2,)*7),(5,4,(2,2,2,2,1)),(6,5,(2,)*6)]:
    t=time.time();g=find(k,r,sz);print(k,r,'N=',sum(sz),'conj',4*r-k-2,'found' if g else None,is_good(*g,k,r) if g else '',round(time.time()-t,1),flush=True)
    if g and k>=7: print('  sizes',sz,'nonedges',[p for p in I.combinations(range(sum(sz)),2) if g[0][p[0]]!=g[0][p[1]] and p not in g[1]],flush=True)
