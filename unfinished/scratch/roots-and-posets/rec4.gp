\r rec2base.gp
mins(names,L,mx)={my(res=List());for(sz=2,mx,forsubset([#L,sz],S,my(ok=1);foreach(res,R,if(#setintersect(Set(R),Set(Vec(S)))==#R,ok=0;break));if(!ok,next);my(r=rel(vector(sz,i,L[S[i]])));if(#r==1&&prod(i=1,sz,r[i,1]!=0),listput(res,Vec(S));print(vector(sz,i,names[S[i]])," ",r[,1]~))))};
A=11;B=16;
print("fixed A");
mins(["B+1","uB","B-1","uB-2","B-3","u2B-1","B-2u3","B-4u"],[F(A,B+1),u*F(A,B),F(A,B-1),u*F(A,B-2),F(A,B-3),u^2*F(A,B-1),u^3*F(A,B-2),u*F(A,B-4)],8);
print("third");
mins(["A,B","A-1,B+1","A+1,B-1","uA,B-1","uA-1,B","A-1,B-1","A,B-2","A-2,B","u2A-1,B-1"],[F(A,B),F(A-1,B+1),F(A+1,B-1),u*F(A,B-1),u*F(A-1,B),F(A-1,B-1),F(A,B-2),F(A-2,B),u^2*F(A-1,B-1)],8);
print("square");
mins(["A,B","uA,B-1","uA-1,B","A-1,B-1","u2A-1,B-1","uA-1,B-2","uA-2,B-1","A-2,B-2","u2 A-2,B-2"],[F(A,B),u*F(A,B-1),u*F(A-1,B),F(A-1,B-1),u^2*F(A-1,B-1),u*F(A-1,B-2),u*F(A-2,B-1),F(A-2,B-2),u^2*F(A-2,B-2)],8);
