// interior polynomial of random connected bipartite graphs (hyperedges e<=7, vertices v<=14): log-concavity / unimodality / no internal zeros
#include <bits/stdc++.h>
using namespace std; mt19937 R; int e,v; vector<int> N; vector<int> mu; 
int comps(int S){ // components of hypergraph restricted to S (on covered vertices)
 int c=0;int left=S;while(left){c++;int s=left&-left;int cov=N[__builtin_ctz(s)];int in=s;left^=s;bool ch=true;while(ch){ch=false;for(int i=0;i<e;i++)if(left>>i&1&&(N[i]&cov)){cov|=N[i];left^=1<<i;ch=true;}}}return c;}
vector<long> poly(){int F=1<<e;mu.assign(F,0);for(int S=1;S<F;S++){int cov=0;for(int i=0;i<e;i++)if(S>>i&1)cov|=N[i];mu[S]=__builtin_popcount(cov)-comps(S);}
 vector<long>h(e+1,0);vector<int>sum(F,0);
 // recursive assign f[i], sums over subsets of first i
 function<void(int)>rec=[&](int i){if(i==e){if(sum[F-1]!=mu[F-1])return;int in=0;for(int a=1;a<e;a++){ // a inactive iff can transfer from a to some smaller b : f-1_a+1_b hypertree
      bool act=true;if(sum[1<<a]>0)for(int b=0;b<a&&act;b++){bool ok=true;for(int S=0;S<F;S++)if((S>>b&1)&&!(S>>a&1)&&sum[S]>=mu[S]){ok=false;break;}if(ok)act=false;}
      if(!act)in++;}h[in]++;return;}
   int B=1<<i;for(int x=0;x<=mu[B];x++){bool ok=true;for(int S=0;S<B;S++){sum[S|B]=sum[S]+x;if(sum[S|B]>mu[S|B]){ok=false;break;}}if(!ok)break;rec(i+1);}};
 rec(0);while(h.size()>1&&!h.back())h.pop_back();return h;}
int main(int c,char**a){R.seed(atoi(a[1]));double T=atof(a[2]);int em=atoi(a[3]),vm=atoi(a[4]);auto t0=chrono::steady_clock::now();long n=0,lc=0,um=0;double worst=1e9;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){e=3+R()%(em-2);v=3+R()%(vm-2);double p=(1.5+(R()%100)/40.)/max(1,min(e,v));N.assign(e,0);for(auto&x:N)for(int j=0;j<v;j++)if((R()%1000)/1000.<p)x|=1<<j;
  int cov=0;bool z=false;for(int x:N){cov|=x;if(__builtin_popcount(x)<2)z=true;}if(z||cov!=(1<<v)-1||comps((1<<e)-1)!=1)continue;
  auto h=poly();n++;double w=1e9;for(size_t i=1;i+1<h.size();i++)w=min(w,(double)h[i]*h[i]/(h[i-1]*(double)h[i+1]));
  bool dn=false,bad=false;for(size_t i=1;i<h.size();i++){if(h[i]<h[i-1])dn=true;else if(h[i]>h[i-1]&&dn)bad=true;}
  if(w<1)lc++;if(bad)um++;if(w<worst||bad){worst=min(w,worst);printf("%s w=%.4f e=%d v=%d N:",bad?"NONUNIMODAL":"",w,e,v);for(int x:N)printf(" %d",x);printf(" h:");for(long x:h)printf(" %ld",x);puts("");fflush(stdout);if(bad)break;}}
 printf("n %ld nonLC %ld nonunimodal %ld\n",n,lc,um);}
