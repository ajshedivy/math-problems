#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U;
// cone {x in R^k: V x>=0}, V n x k row major, rank k. returns count, facets (zero sets) in out
extern "C" int dd(int n,int k,const double*V,U*out,int maxr){
  const double E=1e-8; auto dot=[&](int i,const double*r){double s=0;for(int j=0;j<k;j++)s+=V[i*k+j]*r[j];return s;};
  vector<int> idx; vector<vector<double>> B; // gram-schmidt pick, greedy
  vector<char> used(n,0);
  for(int i=0;i<n&&(int)idx.size()<k;i++){vector<double> v(V+i*k,V+i*k+k); for(int t=0;t<2;t++)for(auto&b:B){double s=0;for(int j=0;j<k;j++)s+=v[j]*b[j];for(int j=0;j<k;j++)v[j]-=s*b[j];} double nn=0;for(double x:v)nn+=x*x; if(nn>1e-9){nn=sqrt(nn);for(double&x:v)x/=nn;B.push_back(v);idx.push_back(i);used[i]=1;}}
  if((int)idx.size()<k) return -2;
  vector<vector<double>> A(k,vector<double>(2*k,0)); for(int i=0;i<k;i++){for(int j=0;j<k;j++)A[i][j]=V[idx[i]*k+j];A[i][k+i]=1;}
  for(int c=0;c<k;c++){int p=c;for(int i=c;i<k;i++)if(fabs(A[i][c])>fabs(A[p][c]))p=i;swap(A[p],A[c]);double q=A[c][c];for(double&x:A[c])x/=q;for(int i=0;i<k;i++)if(i!=c){double f=A[i][c];if(f!=0)for(int j=0;j<2*k;j++)A[i][j]-=f*A[c][j];}}
  vector<vector<double>> R(k,vector<double>(k)); vector<U> Z(k,0);
  auto norm=[&](vector<double>&r){double m=0;for(double x:r)m=max(m,fabs(x));for(double&x:r)x/=m;};
  for(int c=0;c<k;c++){for(int j=0;j<k;j++)R[c][j]=A[j][k+c];norm(R[c]);for(int i=0;i<k;i++)if(i!=c)Z[c]|=1ULL<<idx[i];}
  int left=n-k;
  while(left--){ // choose constraint with fewest negatives
    int bi=-1;long bn=LONG_MAX; for(int i=0;i<n;i++)if(!used[i]){long p=0,q=0;for(auto&r:R){double d=dot(i,r.data());if(d<-E)q++;else if(d>E)p++;} if(p*q<bn){bn=p*q;bi=i;}}
    int i=bi;used[i]=1; vector<double> val(R.size()); vector<int>P,N; vector<vector<double>> R2;vector<U> Z2;
    for(size_t j=0;j<R.size();j++){val[j]=dot(i,R[j].data()); if(val[j]>E)P.push_back(j);else if(val[j]<-E)N.push_back(j);}
    for(int p:P)for(int q:N){U c=Z[p]&Z[q]; if(__builtin_popcountll(c)<k-2)continue; bool ok=true; for(size_t s=0;s<R.size();s++)if((Z[s]&c)==c&&(int)s!=p&&(int)s!=q){ok=false;break;} if(!ok)continue;
      vector<double> r(k);for(int j=0;j<k;j++)r[j]=val[p]*R[q][j]-val[q]*R[p][j];norm(r);R2.push_back(r);Z2.push_back(c|1ULL<<i); if((int)(R2.size()+R.size())>maxr)return -1;}
    for(size_t j=0;j<R.size();j++)if(val[j]>=-E){U z=Z[j];if(val[j]<=E)z|=1ULL<<i;R2.push_back(R[j]);Z2.push_back(z);}
    R.swap(R2);Z.swap(Z2);}
  for(size_t j=0;j<R.size();j++)out[j]=Z[j]; return R.size();}
