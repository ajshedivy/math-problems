from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
from nearord import build
cl,nv,P=build(5,25)
for lo,hi in [(1,15),(17,25)]:
    a=CardEnc.atleast(lits=list(range(1,26)),bound=lo,top_id=nv,encoding=EncType.seqcounter)
    b=CardEnc.atmost(lits=list(range(1,26)),bound=hi,top_id=max(nv,a.nv),encoding=EncType.seqcounter) if hi<25 else None
    with Cadical153(bootstrap_with=cl+a.clauses+(b.clauses if b else [])) as S: print(25,lo,hi,S.solve(),flush=True)
