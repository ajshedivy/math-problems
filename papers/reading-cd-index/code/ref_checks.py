from ref_lib import *
show=lambda c:' '.join(f'{w}:{x}' for w,x in c.items())
# Stanley's decomposition: monotonicity in h_i=h_{d-i}
for d in range(2,11):
    base=simplicial([1]+[0]*(d-1)+[1]) if d else 0
    for i in range(1,d//2+1):
        h=[1]+[0]*(d-1)+[1]; h[i]+=1
        if i!=d-i: h[d-i]+=1
        q=simplicial(h); assert all(q[w]>=base[w] for w in q)
print('monotone in h for d=2..10')
for d in (2,3):
    for n in range(d+1,12): assert cyc(d,n)==sta(d,n)
# cyclic polytope h-vector from Gale evenness
for d in range(2,7):
    for n in range(d+1,d+5):
        F=[S for S in itertools.combinations(range(n),d) if all(sum(a<t<b for t in S)%2==0 for a,b in itertools.combinations([i for i in range(n) if i not in S],2))]
        for i in range(d+1):
            fi=len({c for S in F for c in itertools.combinations(S,i)})
            assert fi==sum(comb(d-j,i-j)*comb(n-d-1+min(j,d-j),min(j,d-j)) for j in range(i+1))
print('Gale ok')
G=RA([(0,1)]); c,r=cdint(G,(0,1),(0,1,2,3,4,0,1)); print(r,show(c)); print('sta',show(sta(4,7)),'\ncyc',show(cyc(4,7)))
# family (i)
for k in (2,3):
  for m in (3,4):
    G=RA(itertools.combinations(range(k),2)); a=tuple(range(k)); b=tuple(range(k,k+m))
    c,r=cdint(G,a,a+b+a); d=k+m-1; l=2*k+m; w='c'*(d-3)+'dc'
    assert r[d]==l and r[d-1]==comb(l,2)-k and c[w]-sta(d,l)[w]==comb(k,2) and leq(c,cyc(d,l)); print('(i)',k,m,d,'ok')
# family (ii), rank sizes by direct counting; full cd-index for k=1
G=RA([])
for k,j,z in ((1,2,(3,3)),(1,2,(4,3)),(2,2,(3,3)),(1,3,(4,4,4))):
    u=tuple(range(k)); v=u; nxt=k
    for q in z: v+=tuple(range(nxt,nxt+q))+u; nxt+=q
    L={v}; l=len(v)
    def above(x,y): # u subword
        it=iter(x); return all(t in it for t in y)
    for i in range(1,j+1):
        L={y for x in L for y in G.cov(x)}; assert sum(above(x,u) for x in L)==comb(l,i)
    print('(ii)',k,j,z,'d',l-k-1,'ok')
c,r=cdint(G,(0,),(0,1,2,3,0,4,5,6,0)); print('(ii) k=1 d=7',r,c['ccccdc']-sta(7,9)['ccccdc'],leq(c,cyc(7,9)))
G4=RA([]); c,r=cdint(G4,(0,),(0,1,2,3,0,1,2,3,0)); print('012301230',r)
c,r=cdint(G4,(1,2,0,1),(1,2,0)*3+(1,)); print('Graham',r,show(c)); print(show(sta(5,10)))
S=Sym(); c,r=cdint(S,(1,3,2,4),(3,4,1,2)); print(r,c)
u=sum(((4*i+1,4*i+3,4*i+2,4*i+4) for i in range(4)),()); v=sum(((4*i+3,4*i+4,4*i+1,4*i+2) for i in range(4)),())
I=interval(S,u,v); print('S16',[len(x) for x in I[0]])
G=RA([(0,2),(1,4)]); c,r=cdint(G,G.nf((4,1,2,3)),G.nf((1,4,2,3,0,1,4,2,3))); print(r,show(c),'|',show(sta(4,9)))
# exhaustive S4,S5
for n in (3,4,5):
    N=eq=st=0
    for v in itertools.permutations(range(n)):
        for u in itertools.permutations(range(n)):
            if S.len(v)-S.len(u)>=3:
                R=cdint(S,u,v)
                if R: 
                    N+=1; c=R[0]; d=S.len(v)-S.len(u)-1; l=S.len(v); assert leq(c,cyc(d,l)) and min(c.values())>=0; st+=not leq(c,sta(d,l)); eq+=(c==cyc(d,l) and d>=4 and l>d+1)
    print('S',n,N,'stacked viol',st,'eq',eq)
