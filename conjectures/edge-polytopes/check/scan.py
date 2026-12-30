"""Which members of the closed-form families violate the strip, and the smallest D found in each (h* from the formulas)."""
from roots import *
from multiprocessing import Pool
def job(name):
    n,E=graphs.graph(name);D=n-1 if name[0]=='H' else n-2
    return D,name,routh(E_from_h(h_formula(name),D)(fmpz_poly([D-1,1])))
if __name__=='__main__':
    L=[]
    for m in range(3,13):
        for k in range(1,25):
            for f,D in(('S',m*(2*k-1)),('T',2*m*(k-1)),('H',m*(2*k+1))):
                if 20<=D<=112: L.append(('%s_%d_%d'%(f,k,m)) if f=='H' else '%s_%d_%d'%(f,m,k))
    L+=['K4_%d'%k for k in range(3,11)]
    with Pool(3) as p: R=sorted(p.imap_unordered(job,L))
    print(len(R),'graphs with 20<=D<=112(K4: to 116); violations:',[r for r in R if r[2]])
