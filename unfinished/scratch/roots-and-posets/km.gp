B=vector(400);bin(d)={if(B[d+1]==0,B[d+1]=prod(k=0,d-1,(t-k))/d!);B[d+1]};
basis=vector(400);
\\ real polynomial of y for x^j-term at t=-1/2+iy, combined j and d-j
bas(d)={if(basis[d+1]==0,my(b=bin(d));basis[d+1]=vector(d+1,j,my(p=subst(b,t,-1/2+I*y+d-(j-1)));if(d%2,p/I,p)));basis[d+1]};
cnt=0;bad=0;
t1(a,h)={my(d=#h-1,b=bas(d),F=real(sum(j=1,d+1,h[j]*b[j])));cnt++;if(d%2,F=F/y);my(G=substpol(F,y^2,z));my(s=G/gcd(G,G'));my(r=polsturm(s,[0,oo]));if(r<poldegree(s),bad++;if(bad<40,print("NOT CL ",a," h=",h," roots ",r," of ",poldegree(s))))};
tr3(d,h)={my(b=bas(d),F=real(sum(j=1,d+1,h[j]*b[j])));if(d%2,F=F/y);substpol(F,y^2,z)};
