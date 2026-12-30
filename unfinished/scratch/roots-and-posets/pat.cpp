// limit function q(eta)=sum over (p,n) flow-feasible in pattern graph of prod a_i^{p_i+n_i}/(p_i!n_i!) (-eta^2)^m
#include <bits/stdc++.h>
using namespace std; mt19937 R; int r,M;
vector<vector<int>> comp_[40];
void gen(int m,int i,vector<int>&c,vector<vector<int>>&o){if(i==r-1){c[i]=m;o.push_back(c);return;}for(int x=0;x<=m;x++){c[i]=x;gen(m-x,i+1,c,o);}}
double lf[40];
double coef[40];
// group by subset sums: feasible(p,n): for all T: p(T)<=n(N(T))
void coefs(const vector<int>&adj,const vector<double>&a){int F=1<<r;vector<int>NT(F,0);for(int T=1;T<F;T++)for(int i=0;i<r;i++)if(T>>i&1)NT[T]|=adj[i];
 // only maximal conditions: skip T if NT = full
 vector<int>Ts;for(int T=1;T<F;T++)if(NT[T]!=F-1)Ts.push_back(T);
 for(int m=0;m<=M;m++){auto&C=comp_[m];double s=0;int K=C.size();vector<double>w(K);vector<vector<signed char>>pt(K),nt(K);for(int k=0;k<K;k++){double l=0;for(int i=0;i<r;i++)l+=C[k][i]*log(a[i]+1e-300)-lf[C[k][i]];w[k]=exp(l);for(int T:Ts){int x=0,y=0;for(int i=0;i<r;i++){if(T>>i&1)x+=C[k][i];if(NT[T]>>i&1)y+=C[k][i];}pt[k].push_back(x);nt[k].push_back(y);}}
  for(int k=0;k<K;k++)for(int l=0;l<K;l++){bool ok=true;for(size_t t=0;t<Ts.size();t++)if(pt[k][t]>nt[l][t]){ok=false;break;}if(ok)s+=w[k]*w[l];}coef[m]=s;}}
int main(int c,char**v){r=atoi(v[1]);M=atoi(v[2]);double T=atof(v[3]);R.seed(atoi(v[4]));double emax=atof(v[5]);for(int i=1;i<40;i++)lf[i]=lf[i-1]+log(i);for(int m=0;m<=M;m++){vector<int>q(r);gen(m,0,q,comp_[m]);}
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};double gb=0;long it=0;
 auto sup=[&](const vector<int>&adj,const vector<double>&a,double&eb){coefs(adj,a);double m=0;bool neg=false;for(double e=0.1;e<=emax;e+=0.05){double s=0,p=1;for(int i=0;i<=M;i++){s+=coef[i]*p;p*=-e*e;}if(s<0)neg=true;/* after first local min */ static double prev;if(e<0.11)prev=1;if(fabs(s)>m&&(neg||s>prev)){m=fabs(s);eb=e;}prev=s;}return m;};
 while(el()<T){vector<int>adj(r,0);for(int i=0;i<r;i++)for(int j=i;j<r;j++)if(R()%2)adj[i]|=1<<j,adj[j]|=1<<i;bool z=false;for(int x:adj)if(!x)z=true;if(z)continue;int s=1;for(int i=0;i<r;i++)for(int j=0;j<r;j++)if(s>>j&1)s|=adj[j];if(s!=(1<<r)-1)continue;
  vector<double>a(r);auto nrm=[&](vector<double>&x){double t=0;for(double y:x)t+=y;for(double&y:x)y/=t;};for(double&x:a)x=0.05+(R()%1000)/1000.;nrm(a);double e=0;double cur=sup(adj,a,e);
  for(int st=0;st<25&&el()<T;st++){auto b=a;b[R()%r]*=exp(((R()%2000)/1000.-1));nrm(b);double e2=0;double x=sup(adj,b,e2);it++;if(x>cur){cur=x;a=b;e=e2;}}
  if(cur>gb){gb=cur;printf("r=%d sup %.4f eta %.2f adj",r,cur,e);for(int x:adj)printf(" %d",x);printf(" a");for(double x:a)printf(" %.3f",x);puts("");fflush(stdout);}}
 printf("it %ld best %.4f\n",it,gb);}
