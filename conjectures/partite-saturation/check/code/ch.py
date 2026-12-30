import re,ast
from ind import *
s=open('../../code/partite.py').read()
CH=ast.literal_eval(re.search(r'^CH=(\{.*\})$',s,re.M).group(1))
for k,(parts,non) in CH.items():
    P={v:i for i,p in enumerate(parts) for v in p};n=len(P);non=set(map(frozenset,non))
    print(k,n,(5*k-7)/2,is_good([P[v] for v in range(n)],[e for e in I.combinations(range(n),2) if P[e[0]]!=P[e[1]] and frozenset(e) not in non],k,k-1),flush=True)
m=re.search(r'^g1110=from_non\((\[.*?\]),(\[.*\])\)$',s,re.M);sz=ast.literal_eval(m.group(1));non=set(map(frozenset,ast.literal_eval(m.group(2))))
P=[i for i,a in enumerate(sz) for _ in range(a)];print(11,len(P),is_good(P,[e for e in I.combinations(range(len(P)),2) if P[e[0]]!=P[e[1]] and frozenset(e) not in non],11,10))
