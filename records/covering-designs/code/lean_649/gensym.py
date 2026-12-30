import sys,random,heapq
from itertools import combinations
f=sys.argv[1];NAME=sys.argv[2];PARTS=8
G=[tuple(map(int,l.split())) for l in open('/tmp/grp2.txt')];I=tuple(range(49));random.seed(1)
def close(gs):
    S={I};q=[I]
    for x in q:
        for g in gs:
            y=tuple(g[i] for i in x)
            if y not in S:S.add(y);q.append(y)
    return S
best=None
def bfs(P,start):
    w={start:(1,0)};q=[start]
    for S in q:
        for d in (0,1):
            T=tuple(sorted(P[d][i] for i in S))
            if T not in w:w[T]=(2*w[S][0]+d,w[S][1]+1);q.append(T)
    return w
for _ in range(60):
    P=random.sample(G,2)
    if len(close(P))<len(G):continue
    seen={};mx=0
    for c in combinations(range(49),3):
        if c not in seen:
            w=bfs(P,c);seen.update(w);mx=max(mx,max(x[1] for x in w.values()))
    if best is None or mx<best[0]:best=(mx,P)
mx,P=best;print('longest word',mx);assert mx<=31
Q=[tuple(sorted(range(49),key=lambda x:p[x])) for p in P]
# base triples: smallest element of each orbit
word={};reps=[]
for c in combinations(range(49),3):
    if c not in word:
        for T,(w,d) in bfs(P,c).items():word[T]=(w,len(reps))
        reps.append(c)
print('base triples',len(reps))
B=[tuple(sorted(int(x)-1 for x in l.split())) for l in open(f) if l.strip()];N=len(B);assert len(set(B))==N
# keep orbits together
S=set(B);order=[]
for b in B:
    if b in S:
        S.discard(b);q=[b]
        for x in q:
            for p in P:
                y=tuple(sorted(p[i] for i in x))
                if y in S:S.discard(y);q.append(y)
        order+=q
B=order;assert len(B)==N;pos={b:i for i,b in enumerate(B)}
mk=lambda b:sum(1<<x for x in b)
nl=(N+63)//64;assert nl*64<=2**17
def leaf(i):
    t=B[64*i:64*i+64];return len(t)-1,sum(mk(b)<<(49*j) for j,b in enumerate(t))
def cert(i,p):
    return sum(pos[tuple(sorted(p[x] for x in b))]<<(17*j) for j,b in enumerate(B[64*i:64*i+64]))
shape={};out=[];trav=[];cnt=[0]
def build(ids,top):
    if len(ids)==1:
        trav.append(ids[0]);n,c=leaf(ids[0]);return f'(.leaf {n} {hex(c)})'
    s=f'(.node {build(ids[0::2],False)}\n {build(ids[1::2],False)})'
    if 24<len(ids)<=60:
        nm=f't{cnt[0]}';cnt[0]+=1;out.append(f'def {nm} : Tree := {s}');shape[nm]=1;return nm
    return s
root=build(list(range(nl)),True)
D=[f'''import Sym
/-!
{N} tickets of 6 numbers from 0..48, stored in a binary tree. A leaf `(.leaf n c)` holds n+1 tickets packed
into the number c, 49 bits each. P0 and P1 are two symmetries of the design, Q0 and Q1 their inverses.
-/
set_option maxRecDepth 100000
namespace {NAME}
open Sym''']+out+[f'def tree : Tree := {root}','/-- the design: the list of all tickets -/','def design : List Nat := tree.toList']
pk=lambda p:hex(sum(y<<(6*x) for x,y in enumerate(p)))
for i in (0,1):D+=[f'def P{i} : Nat := {pk(P[i])}',f'def Q{i} : Nat := {pk(Q[i])}']
D.append(f'end {NAME}');open(NAME+'_Data.lean','w').write('\n'.join(D)+'\n')
for g in (0,1):
    cs=[hex(cert(i,P[g])) for i in trav]
    open(f'{NAME}_Closed{g}.lean','w').write(f'''import {NAME}_Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {NAME}
open Sym
'''+'\n'.join(f'def z{g}_{i//200} : List Nat := [\n'+',\n'.join(cs[i:i+200])+']' for i in range(0,len(cs),200))+f'''
def cert{g} : List Nat := {' ++ '.join(f'z{g}_{i}' for i in range((len(cs)+199)//200))}
theorem inv{g} : Inv P{g} Q{g} := by
  have h : ∀ x ∈ List.range 49, app Q{g} x < 49 ∧ app P{g} (app Q{g} x) = x := by decide +kernel
  exact fun x hx => h x (List.mem_range.mpr hx)
theorem img{g} : ∀ x, x < 49 → app P{g} x < 49 := by
  have h : ∀ x ∈ List.range 49, app P{g} x < 49 := by decide +kernel
  exact fun x hx => h x (List.mem_range.mpr hx)
theorem closed{g} : Closed P{g} design := by
  have h : (closedTest tree P{g} tree cert{g}).1 = true := by decide +kernel
  exact closedTest_spec tree P{g} img{g} tree cert{g} h
end {NAME}
''')
# tickets needed for each base triple
bp={}
for i,b in enumerate(B):
    for p in combinations(b,2):bp.setdefault(p,[]).append(i)
R=[];tot=0
for r in reps:
    rs=set(r);cand={i for p in combinations(r,2) for i in bp.get(p,[])};xs=[x for x in range(49) if x not in rs]
    cov={}
    for i in cand:
        o=[x for x in B[i] if x not in rs]
        if len(o)==3:
            c={tuple(sorted((x,y,z))) for x,y in combinations(o,2) for z in xs if z!=x and z!=y}
        else:c=set(combinations(o,3))
        cov[i]=c
    need=set(combinations(xs,3));h=[(-len(c),i) for i,c in cov.items()];heapq.heapify(h);sel=[]
    while need:
        n,i=heapq.heappop(h);g=len(cov[i]&need)
        if g==0:continue
        if h and -h[0][0]>g:heapq.heappush(h,(-g,i));continue
        sel.append(i);need-=cov[i]
    tot+=len(sel);R.append((r,sel))
print('ticket look-ups',tot,'max',max(len(s) for r,s in R))
for q in range(PARTS):
    part=list(range(q,len(R),PARTS))
    s=[f'import {NAME}_Data','set_option maxRecDepth 100000','set_option maxHeartbeats 0',f'namespace {NAME}','open Sym']
    for i in part:
        r,sel=R[i];s.append(f'theorem r{i} : CovSup design [{r[0]}, {r[1]}, {r[2]}] :=\n  repTest_spec tree ⟨{r[0]}, {r[1]}, {r[2]}, {len(sel)}, {hex(sum(x<<(17*j) for j,x in enumerate(sel)))}⟩ (by decide +kernel)')
    s.append(f'end {NAME}');open(f'{NAME}_R{q}.lean','w').write('\n'.join(s)+'\n')
rows=[]
for a in range(49):
    row=[]
    for b in range(49):
        row.append(sum((word[a,b,c][0]*256+word[a,b,c][1])<<(40*c) for c in range(b+1,49)) if b>a else 0)
    rows.append('['+', '.join(hex(x) if x else '0' for x in row)+']')
TP=4
hdr=lambda extra='':f"""import {NAME}_Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {NAME}
open Sym
"""
nt=cnt[0]
for q in range(TP):
    ids=[i for i in range(nt) if i%TP==q]
    open(f'{NAME}_S{q}.lean','w').write(hdr()+'\n'.join(f'theorem s{i} : allT sixOf49 t{i} = true := by decide +kernel' for i in ids)+f'\nend {NAME}\n')
open(f'{NAME}_Reps.lean','w').write(hdr()+f"def reps : List (List Nat) := [{', '.join('['+', '.join(map(str,r))+']' for r in reps)}]\nend {NAME}\n")
for q in range(TP):
    ids=[a for a in range(49) if a%TP==q]
    open(f'{NAME}_T{q}.lean','w').write(hdr().replace('_Data','_Reps')+'\n'.join(f'theorem w{a} : ∃ row, rowTest Q0 Q1 reps row {a} = true :=\n  ⟨{rows[a]}, by decide +kernel⟩' for a in ids)+f'\nend {NAME}\n')
def term(ids_names):
    pass
import re as _re
sk=_re.sub(r'\s+',' ',root).replace('(.node','(allT_node');sk=_re.sub(r'\bt(\d+)\b',r's\1',sk)
open(NAME+'.lean','w').write('\n'.join(f'import {NAME}_R{q}' for q in range(PARTS))+''.join(f'\nimport {NAME}_S{q}\nimport {NAME}_T{q}' for q in range(TP))+f'''
import {NAME}_Closed0
import {NAME}_Closed1
/-!
{N} tickets of 6 numbers from 49 guarantee 5 correct numbers in every draw of 6.
Checked by Lean's kernel alone: no `native_decide`, so the compiler is not trusted.
How it works: the design is mapped to itself by two permutations P0 and P1 of the 49 numbers. Their products move
every set of three numbers to one of {len(reps)} base triples, and all draws containing a base triple are checked one by one.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {NAME}
open Sym
theorem triples : ∀ a, a < 49 → ∃ row, rowTest Q0 Q1 reps row a = true
'''+'\n'.join(f'  | {a}, _ => w{a}' for a in range(49))+f'''
  | n+49, h => absurd h (by omega)
theorem reps_ok : ∀ S ∈ reps, CovSup design S := by
  intro S hS
  simp only [reps, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with {' | '.join(['rfl']*len(reps))}
'''+'\n'.join(f'  · exact r{i}' for i in range(len(reps)))+f'''

/-- there are {N} tickets -/
theorem size : design.length = {N} := (leaves_eq tree).trans (by decide +kernel)
/-- every ticket is a set of 6 of the 49 numbers -/
theorem tickets_ok : ∀ B ∈ design, B < 2^49 ∧ hits B (List.range 49) = 6 := by
  have h : allT sixOf49 tree = true := {sk}
  exact fun B hB => sixOf49_spec (allT_spec _ tree h B hB)
/-- every draw of 6 numbers (in increasing order) shares at least 5 numbers with some ticket -/
theorem covers : ∀ D : List Nat, D.length = 6 → D.Pairwise (· < ·) → (∀ x ∈ D, x < 49) →
    ∃ B ∈ design, 5 ≤ hits B D :=
  all_draws closed0 closed1 inv0 inv1 reps triples reps_ok
end {NAME}
#print axioms {NAME}.size
#print axioms {NAME}.tickets_ok
#print axioms {NAME}.covers
''')
