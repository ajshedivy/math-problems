#include <bits/stdc++.h>
using namespace std;
int p,N,K;vector<int>in,lev;
long long cost(int &unc,int &bad){unc=0;bad=0;
 for(int a=0;a<N;a++)if(in[a])for(int d=1;d<N;d++){int j=1;while(j<p&&in[(a+j*d)%N])j++;if(j==p)bad++;}
 for(int x=0;x<N;x++)if(!in[x]){bool c=false;for(int d=1;d<N&&!c;d++){int prev=-1;bool ok=true;for(int i=p-1;i>=1;i--){int y=((x-i*d)%N+N)%N;if(!in[y]){ok=false;break;}int r=y+N*lev[y];if(r<=prev){ok=false;break;}prev=r;}if(ok)c=true;}if(!c)unc++;}
 return 3LL*bad+unc;}
int main(int c,char**v){p=atoi(v[1]);N=atoi(v[2]);K=atoi(v[3]);long long iters=atoll(v[4]);mt19937 g(atoi(v[5]));double T0=atof(v[6]);
 in.assign(N,0);lev.assign(N,0);
 // init: S_p digits-like random
 for(int x=0;x<N;x++)in[x]=(g()%3==0);in[0]=1;for(int x=0;x<N;x++)lev[x]=g()%K;lev[0]=0;
 int u,b;long long cur=cost(u,b),best=cur;
 for(long long it=0;it<iters;it++){double T=T0*(1-(double)it/iters)+0.01;
  int x=1+g()%(N-1);int t=g()%3;int oi=in[x],ol=lev[x];
  if(t==0)in[x]^=1;else if(t==1)lev[x]=g()%K;else{in[x]^=1;lev[x]=g()%K;}
  long long nc=cost(u,b);
  if(nc<=cur||exp((cur-nc)/T)>(g()%100000)/100000.0){cur=nc;if(cur<best){best=cur;}if(cur==0){int n=0;for(int y=0;y<N;y++)n+=in[y];printf("FOUND N=%d size=%d :",N,n);for(int y=0;y<N;y++)if(in[y])printf(" %d",y+N*lev[y]);puts("");return 0;}}
  else{in[x]=oi;lev[x]=ol;}
 }
 printf("N=%d best=%lld\n",N,best);}
