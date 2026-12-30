# Every group G' that can realise the polytope: L = Lx x Ly, Lx regular of order 32 in Ax, Ly regular of order 9 in Ay,
# each with transitive centraliser. Then all usable point stabilisers H (all cosets of H must be splits), min degree for dim 29.
s:=5;; t:=2;;
Xs:=Tuples([0,1],s);; Ys:=Tuples([0,1,2],t);;
mk:=function(D,f) return PermList(List(D,v->Position(D,f(v)))); end;;
flip:=mk(Xs,function(v) local w; w:=ShallowCopy(v); w[1]:=1-w[1]; return w; end);;
Ax:=Group(Concatenation([flip],List(GeneratorsOfGroup(SymmetricGroup(s)),p->mk(Xs,v->Permuted(v,p)))));;
mp:=p->mk(Ys,function(v) local w; w:=ShallowCopy(v); w[1]:=(w[1]+1)^p-1; return w; end);;
Ay:=Group(Concatenation([mp((1,2,3)),mp((1,2))],List(GeneratorsOfGroup(SymmetricGroup(t)),p->mk(Ys,v->Permuted(v,p)))));;
Print("|Ax|,|Ay| = ",Size(Ax),", ",Size(Ay),"\n");
good:=function(A,n) local S,sub,r;
  S:=SylowSubgroup(A,FactorsInt(n)[1]);
  sub:=Filtered(List(ConjugacyClassesSubgroups(S),Representative),U->Size(U)=n and IsRegular(U,[1..n]));
  Print("order ",n,": regular subgroups up to Sylow conjugacy ",Length(sub));
  r:=Filtered(sub,U->IsTransitive(Centralizer(A,U),[1..n]));
  Print(", with transitive centraliser ",Length(r),", types ",List(r,StructureDescription),"\n"); return r; end;;
LX:=good(Ax,32);; LY:=good(Ay,9);;

for k in [1..Length(LX)] do PrintTo(Concatenation("LX",String(k),".txt"),List(GeneratorsOfGroup(LX[k]),g->ListPerm(g,32)),"\n"); od;
PrintTo("LY1.txt",List(GeneratorsOfGroup(LY[1]),g->ListPerm(g,9)),"\n");
QUIT;
