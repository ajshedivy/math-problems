from ref_lib import *
for d in range(4,8):
    for k in range(2,(13 if d==4 else 9 if d==5 else 6)):
        l=d+k+1; G=RA([(0,1)]); v=tuple(i%(d+1) for i in range(l)); c,r=cdint(G,G.nf(v[:k]),G.nf(v)); S=sta(d,l); w='c'*(d-3)+'dc'
        print(d,k,'excess',c[w]-S[w],'extra pairs',(k+d-1)//(d+1),'fd',r[d]==l,'le cyc',leq(c,cyc(d,l)),flush=True)
