c=vector(90);c[1]=1;c[2]=u;for(k=1,87,c[k+2]=(u*c[k+1]+k*c[k])/(k+1));
T(q)=sum(k=0,poldegree(q),polcoef(q,k)*c[k+1]);
F(A,B)=if(A<0||B<0,0,T(sum(i=0,min(A,B),binomial(2*i,i)/4^i*binomial(A,i)*binomial(B,i)*(s^2-1)^i*s^(A+B+1-2*i))));
rel(L)={my(D=vecmax(apply(p->poldegree(p),L)));matker(matrix(D+1,#L,i,j,polcoef(L[j],i-1,u)))};
\\ subsets
