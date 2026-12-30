"""Rebuild the candidate from the [82,16,42] constacyclic parent exactly as printed on codetables.de
(polynomial copied from the live page by this session), shorten at S, puncture at P (0-based, from the README),
and test whether the result spans the same code as candidate_generator.txt."""
import sys, numpy as np
terms="x^66 + x^65 + x^63 + x^62 + x^59 + 2*x^58 + 2*x^57 + 2*x^56 + x^55 + 2*x^54 + 2*x^52 + x^51 + x^50 + x^49 + 2*x^48 + x^44 + x^43 + x^41 + x^40 + 2*x^39 + x^38 + x^37 + x^36 + x^35 + 2*x^31 + x^30 + 2*x^29 + x^28 + x^27 + x^26 + 2*x^25 + 2*x^23 + x^22 + 2*x^18 + 2*x^17 + x^16 + 2*x^15 + 2*x^14 + 2*x^12 + 2*x^11 + 2*x^10 + x^9 + 2*x^8 + 2*x^7 + x^4 + 2*x^3 + 2*x + 1"
g=[0]*67
for t in terms.split(' + '):
    c,_,m=t.partition('*') if '*' in t else ('1','',t)
    e=1 if m=='x' else (0 if m=='1' else int(m.split('^')[1]))
    g[e]=int(c)
n0=82
def rref(M):
    M=M.copy()%3; r=0
    for c in range(M.shape[1]):
        p=next((i for i in range(r,len(M)) if M[i,c]),None)
        if p is None: continue
        M[[r,p]]=M[[p,r]]; M[r]=(M[r]*M[r,c])%3   # inverse of a in GF(3) is a
        for i in range(len(M)):
            if i!=r and M[i,c]: M[i]=(M[i]-M[i,c]*M[r])%3
        r+=1
    return M[:r]
# check x^82-2 divisible by g: i.e. g generates a constacyclic code
P_=[0]*83; P_[82]=1; P_[0]=1   # x^82 - 2 = x^82 + 1 over GF(3)
rem=P_[:]
for d in range(82,65,-1):
    f=rem[d]%3
    if f:
        for j in range(67): rem[d-66+j]=(rem[d-66+j]-f*g[j])%3
print("g divides x^82 - 2:", all(v%3==0 for v in rem[:66]))
G=np.array([[0]*i+g+[0]*(n0-67-i) for i in range(16)],dtype=np.int64)
S=[int(x) for x in sys.argv[2].split(",")]; P=[int(x) for x in sys.argv[3].split(",")]
# shorten: subcode vanishing on S. Row-reduce with S columns first.
order=S+[c for c in range(n0) if c not in S]
R=rref(G[:,order])
sub=R[[i for i in range(len(R)) if not R[i,:len(S)].any()]][:,len(S):]
keep=[c for c in range(n0) if c not in S]
cols=[i for i,c in enumerate(keep) if c not in P]
C=sub[:,cols]
cand=np.array([[int(ch) for ch in l.strip()] for l in open(sys.argv[1]) if l.strip()])
print("rebuilt shape",C.shape,"rank",len(rref(C)))
both=rref(np.vstack([C,cand])); print("rank of rebuilt+candidate stacked:",len(both),"-> same code" if len(both)==len(cand)==len(rref(C))==len(rref(cand)) else "-> DIFFERENT")
