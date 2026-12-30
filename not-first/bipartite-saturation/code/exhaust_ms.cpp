// exhaustive: minimum edges of K_{s,t}-saturated n x n bipartite graphs, n<=5 (rows sorted), versus mn - floor(m^2/4), m=s+t-2
#include <cstdio>
#include <vector>
#include <algorithm>
using namespace std; int n,s,t; int r[6],c[6];
static bool K(const int*a,int p,int q){for(int S=0;S<1<<n;S++)if(__builtin_popcount(S)==p){int x=(1<<n)-1;for(int i=0;i<n;i++)if(S>>i&1)x&=a[i];if(__builtin_popcount(x)>=q)return true;}return false;}
static bool fr(){for(int j=0;j<n;j++){c[j]=0;for(int i=0;i<n;i++)if(r[i]>>j&1)c[j]|=1<<i;}return !K(r,s,t)&&!K(c,s,t);}
// wider definition: every non-edge creates a copy THROUGH it (graph may contain K_{s,t})
static bool nc(){for(int j=0;j<n;j++){c[j]=0;for(int i=0;i<n;i++)if(r[i]>>j&1)c[j]|=1<<i;}
 for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(!(r[a]>>b&1)){bool ok=false;
  for(int S=0;S<1<<n&&!ok;S++)if(__builtin_popcount(S)==s-1){if(!(S>>a&1)&&(S&~c[b])==0){int x=r[a];for(int i=0;i<n;i++)if(S>>i&1)x&=r[i];if(__builtin_popcount(x)>=t-1)ok=true;}
   if(!(S>>b&1)&&(S&~r[a])==0){int x=c[b];for(int i=0;i<n;i++)if(S>>i&1)x&=c[i];if(__builtin_popcount(x)>=t-1)ok=true;}}
  if(!ok)return false;}return true;}
int best2;int best;long cnt; static void rec(int i,int e){ if(i==n){if(e<best2&&nc())best2=e;if(e>best||!fr())return;for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(!(r[a]>>b&1)){r[a]|=1<<b;bool f=fr();r[a]&=~(1<<b);if(f)return;}if(e<best){best=e;cnt=0;}cnt++;return;}
 for(int x=i?r[i-1]:0;x<1<<n;x++){r[i]=x;rec(i+1,e+__builtin_popcount(x));}}
int main(){for(n=2;n<=5;n++)for(t=1;t<=n;t++)for(s=1;s<=t;s++){best=best2=99;cnt=0;rec(0,0);int m=s+t-2,f=m*n-m*m/4,n0=max(t,(3*t-s)/2-1);printf("n=%d s=%d t=%d min(free)=%d min(wider)=%d formula=%d %s\n",n,s,t,best,best2,f,best==f&&best2==f?"equal":(n<n0?"below range (n<N)":"MISMATCH"));}}
