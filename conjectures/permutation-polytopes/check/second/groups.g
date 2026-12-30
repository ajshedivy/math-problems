SetPrintFormattingStatus("*stdout*",false);
out:=OutputTextFile("groups.txt",false);; SetPrintFormattingStatus(out,false);
for n in [3..8] do
 for c in ConjugacyClassesSubgroups(SymmetricGroup(n)) do g:=Representative(c);
  if Size(g)>=4 and Size(g)<=36 and (n<=4 or NrMovedPoints(g)=n) then
   PrintTo(out,n," ",Size(g)," ",List(Elements(g),x->ListPerm(x,n)),"\n"); fi; od; od;
CloseStream(out); QUIT;
