# Search for a short case distinction showing that every 2-colouring of [N] has a monochromatic solution of x+ay=abz.
# Usage: python3 find_case_split.py a b N L     (L = largest number of cases to try)
# Example: python3 find_case_split.py 13 6 182 3   Used to find Table 2 of papers/rado-numbers. Standard library only.
import sys,time
def setup(a,b,N):
    cl=set()
    for u in range(1,N//a+1):
        for z in range(1,N+1):
            y=b*z-u
            if 1<=y<=N: cl.add((a*u,y,z))
    occ=[[] for _ in range(N+1)]
    for t in cl:
        for v in set(t): occ[v].append(t)
    return occ
def prop(occ,col,v,k):
    col=dict(col); col[v]=(k,None); q=[v]
    for w in q:
        for t in occ[w]:
            s=set(t); kk=[col[x][0] for x in s if x in col]; un=[x for x in s if x not in col]
            if len(set(kk))!=1: continue
            if not un: return t,col
            if len(un)==1: col[un[0]]=(-kk[0],t); q.append(un[0])
    return None,col
def leaves(occ,col,N,L):
    "refutation with at most L leaves; returns tree or None"
    cand=[]
    if L<2: return None
    for v in range(1,N+1):
        if v in col: continue
        A=prop(occ,col,v,1);B=prop(occ,col,v,-1)
        if A[0] and B[0]: return (v,A,B)
        cand.append((-(len(A[1])*len(B[1])) if not(A[0] or B[0]) else -10**9*1-len((A[1] if B[0] else B[1])),v,A,B))
    cand.sort(key=lambda t:t[:2])
    if L<3: return None
    for _,v,A,B in cand[:12]:
        if A[0]: r=leaves(occ,B[1],N,L-1); 
        elif B[0]: r=leaves(occ,A[1],N,L-1)
        else:
            for la in range(2,L-1):
                r1=leaves(occ,A[1],N,la)
                if r1:
                    r2=leaves(occ,B[1],N,L-la)
                    if r2: return (v,r1,r2)
                    break
            continue
        if r: return (v,A if A[0] else r,r if A[0] else B)
    return None
def show(t,ind=""):
    if isinstance(t[1],dict):
        c,cc=t; need=set(); st=list(set(c))
        while st:
            x=st.pop()
            if x not in need:
                need.add(x)
                if cc[x][1]: st+=[y for y in cc[x][1]]
        print(ind,"X",c," | ".join(f"{x}={'+' if cc[x][0]>0 else '-'}{cc[x][1] or ''}" for x in cc if x in need)); return
    print(ind,"split",t[0]); show(t[1],ind+"  "); show(t[2],ind+"  ")
if __name__=="__main__":
    a,b,N=map(int,sys.argv[1:4]); occ=setup(a,b,N)
    for L in range(2,int(sys.argv[4])+1):
        best=None
        for v in range(1,N+1):
            c,cc=prop(occ,{},v,1)
            t=(c,cc) if c else leaves(occ,cc,N,L)
            if t: best=t; print("L",L,"root",v,"+"); show(t); break
        if best: break
        print("none with",L,flush=True)
