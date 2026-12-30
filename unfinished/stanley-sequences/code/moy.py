import sys, itertools
def stan(p,A,lim):
    ins=bytearray(lim); A=sorted(A)
    for a in A: ins[a]=1
    S=list(A)
    for x in range(A[-1]+1,lim):
        ok=True
        for d in range(1,x//(p-1)+1):
            if all(ins[x-j*d] for j in range(1,p)): ok=False;break
        if ok: ins[x]=1;S.append(x)
    return S
def ismod(p,A,N):
    # A subset [0,N) set
    s=set(A)
    if 0 not in s: return False
    c=set()
    L=sorted(s)
    for a in L:
        for d in range(1,(N-1-a)//(p-2)+1):
            if all(a+j*d in s for j in range(1,p-1)):
                c.add((a+(p-1)*d)%N)
    if c&s: return False
    if len(c)+len(s)!=N: return False
    # full p-free mod N
    for a in L:
        for d in range(1,N):
            if all((a+j*d)%N in s for j in range(1,p)): return False
    return True
def find(p,A,lim):
    S=stan(p,A,lim)
    for i,s in enumerate(S):
        if s>max(A) :
            for N in range(S[i-1]+1,s+1):
                # quick test S = A+N S(0) prefix
                B=S[:i]
                pred={b+N*k for b in B for k in range(p-1)}
                if all((x in pred) for x in S if x<min((p-1)*N,lim)) and ismod(p,B,N): return N,len(B)
    return None
if __name__=="__main__":
    p=5
    for n in range(1,40): print(n,find(p,[0,n],1500),end='; ',flush=True)
    print()
    for T in [(0,),(0,1),(0,1,2),(0,1,2,3)]:
        for i in (1,4): print(T,i,find(5,list(T)+[5*i],1500))
