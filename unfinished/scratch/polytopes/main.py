import sys,math,itertools,random,collections,ctypes,hashlib,time,numpy as np
from cyc import comb,aff
from pynauty import Graph,certificate
lib=ctypes.CDLL('./libdd.so')
def rays(V,maxr=4000):
    n,k=V.shape; V=np.ascontiguousarray(V,dtype=np.float64); out=(ctypes.c_uint64*(maxr+8))()
    r=lib.dd(n,k,V.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),out,maxr)
    if r<0: return None
    return [int(out[i]) for i in range(r)]
def facs(n,Z): return [[t for t in range(n) if z>>t&1] for z in Z]
def cert(n,F):
    adj={n+j:f for j,f in enumerate(F)}
    return hashlib.md5(certificate(Graph(n+len(F),adjacency_dict=adj,vertex_coloring=[set(range(n)),set(range(n,n+len(F)))]))).hexdigest()
def load(fn):
    for line in open(fn):
        t=line.split()
        if t[0]=='G': cur=[(int(t[1]),int(t[2])),None,[]]; 
        elif t[0]=='T': n=cur[0][0]; cur[1]=np.array(list(map(int,t[1:]))).reshape(n,n); 
        else:
            v=[]
            for x in t[1:]:
                if ':' in x:
                    N,c=x.split(':'); N=int(N); v.append(sum(float(eval(a))*math.cos(2*math.pi*i/N) for i,a in enumerate(c.split(','))))
                else: v.append(float(x))
            cur[2].append(np.array(v)); 
            tot=sum(cur[2])
            if abs(tot[0]-(n-1))<1e-6: yield cur
def main(fn,limit,maxf,tlim,seed=0):
    random.seed(seed); D=collections.defaultdict(dict); t0=time.time()
    for (gid,T,C) in load(fn):
        n=gid[0]; c=len(C); seen=set(); cnt=0;skip=0;t1=time.time()
        if 2**c<=limit: subs=(tuple(i for i in range(c) if m>>i&1) for m in range(1,2**c))
        else: subs=(tuple(sorted(random.sample(range(c),random.randint(1,c)))) for _ in range(limit))
        for S in subs:
            if time.time()-t1>tlim: print('time',gid,flush=True);break
            row=1+sum(C[i] for i in S)
            o=np.argsort(row);
            if n>1 and row[o[-1]]-row[o[-2]]<1e-7: continue
            spec=tuple(np.round(row[o],4)+0.0)
            K=row[T]
            d=int(round(row[np.argmax(row)]))
            inv=(spec,)
            if inv in seen: continue
            seen.add(inv)
            w,U=np.linalg.eigh(K/n); V=U[:,w>0.5]*math.sqrt(n)
            assert V.shape[1]==d
            Z=rays(V,maxf)
            if Z is None: skip+=1; continue
            F=facs(n,Z); cnt+=1
            a=aff(n,K); b=comb(n,F)
            if a!=b: print('DIFF',gid,S,'dim',d-1,'fac',len(F),'aff',a,'comb',b,'row',spec,flush=True)
            key=(n,d-1,len(F),cert(n,F))
            if key in D and spec not in D[key]: print('PAIR',key,gid,S,spec,'~',list(D[key].items())[:3],flush=True)
            D[key].setdefault(spec,(gid,S))
        print(gid,'classes',c,'tested',cnt,'skipped',skip,round(time.time()-t1,1),flush=True)
if __name__=='__main__': main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]))
