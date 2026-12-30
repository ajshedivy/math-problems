"""m copies of K_{q+1} glued at one common vertex (m=2: the clique-bowtie B_q of the lluiseriksson repository). D = m q.
Derivation: a clique with hub share c is feasible iff max(0,2max a-|a|) <= c <= |a|, a in Z_{>=0}^q, so with z^2=q-variable
A=((1+z)^q-qz)/(1-z^2)^q, B=1/(1-z^2)^q and the series in z is (A^m-zB^m)/(1-z); keep even powers."""
from roots import *
from multiprocessing import Pool
z=fmpz_poly([0,1]);one=fmpz_poly([1])
def hq(q,m):
    N=((one+z)**q-q*z)**m-z                      # over (1-z^2)^(mq) (1-z)
    N=N*(one+z)                                  # over (1-z^2)^(mq+1)
    h=[int(N[i]) for i in range(0,N.degree()+1,2)]
    while h[-1]==0:h.pop()
    return h
def graph(q,m):
    E=[];n=1
    for _ in range(m):
        v=[0]+list(range(n,n+q));n+=q;E+=[(a,b) for i,a in enumerate(v) for b in v[i+1:]]
    return n,E
def job(a):
    q,m=a;D=q*m;P=E_from_h(hq(q,m),D)
    r0=routh(P);r1=routh(P(fmpz_poly([D-1,1])))
    return D,q,m,r0,r1,float(right(P,D-1)[1].real.mid())
if __name__=='__main__':
    # brute-force check of h* on small cases
    from check_small import count
    for q,m,T in((2,2,5),(3,2,4),(2,3,4),(4,2,3)):
        n,E=graph(q,m);D=q*m;h=hq(q,m)
        assert [count(n,E,t) for t in range(T)]==[sum(h[j]*comb(t+D-j,D) for j in range(min(t,len(h)-1)+1)) for t in range(T)]
    print('small counts agree')
    L=[(q,2) for q in list(range(3,31))+[35,40,45,50]]+[(q,m) for m in range(3,9) for q in range(2,34) if q*m<=99]
    with Pool(4) as p: R=sorted(p.imap_unordered(job,L))
    print('m=2:',[(r[0],r[3],r[4],round(r[5],2)) for r in R if r[2]==2])
    print('strip violations:',[r for r in R if r[4]]);print('best Re/D:',sorted(R,key=lambda r:-r[5]/r[0])[:8])
