// cfg q secs seed wt : hill-climb over parabola-twisted allowed sets. For class d: point pairs {u,u+d} with u in W_d, line pairs {w,w+d} with w in V_d, V_d cap (W_d+squares) empty.
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u64;
static u64 s0,s1;static inline u64 rnd(){u64 a=s0,b=s1;s0=b;a^=a<<23;s1=a^b^(a>>17)^(b>>26);return s1+b;}
int q;
int inner(int mask,const int*C,int iters){vector<pair<int,int>> P;for(int d=1;d<=q/2;d++)for(int u=0;u<q;u++)if(C[d]>>u&1){int b=(u+d)%q;if(mask>>u&1&&mask>>b&1)P.push_back({u,b});}
 int nb[32]={};int m=0,best=0;auto tog=[&](int a,int b){nb[a]^=1<<b;nb[b]^=1<<a;};if(P.empty())return 0;
 for(int it=0;it<iters;it++){auto [a,b]=P[rnd()%P.size()];if(nb[a]>>b&1)continue;pair<int,int> rem[40];int rc=0;bool good=true;
  for(;;){pair<int,int> c[3];int k=0;int w=nb[a]&nb[b];if(w){int x=__builtin_ctz(w);c[0]={a,x};c[1]={x,b};k=2;}else for(int t=nb[a];t&&!k;t&=t-1){int x=__builtin_ctz(t);int z=nb[x]&nb[b]&~(1<<a);if(z){int y=__builtin_ctz(z);c[0]={a,x};c[1]={x,y};c[2]={y,b};k=3;}}
   if(!k)break;auto e=c[rnd()%k];tog(e.first,e.second);m--;rem[rc++]=e;if(rc>1&&rnd()%40){good=false;break;}}
  if(!good){for(int i=0;i<rc;i++)tog(rem[i].first,rem[i].second),m++;continue;}
  tog(a,b);m++;best=max(best,m);}
 return best;}
int main(int c,char**v){q=atoi(v[1]);double secs=atof(v[2]);u64 seed=atoll(v[3]);int mode=atoi(v[4]);s0=seed*0x9E3779B97F4A7C15ull+1;s1=seed^0xD1B54A32D192ED03ull;for(int i=0;i<20;i++)rnd();
 int full=(1<<q)-1,h=q/2,sq=0;for(int x=0;x<q;x++)sq|=1<<(x*x%q);
 auto rot=[&](int m,int t){return ((m<<t)|(m>>(q-t)))&full;};
 auto V=[&](int W){int r=0;for(int u=0;u<q;u++)if(W>>u&1)r|=rot(sq,u);return full&~r;};
 vector<int> cl;map<int,int> back;for(int W=0;W<=full;W++){int w=V(W);back[w]|=W;}for(auto&p:back)cl.push_back(p.second);
 if(seed==1){map<pair<int,int>,int> h2;for(int W:cl)h2[{__builtin_popcount(W),__builtin_popcount(V(W))}]++;for(auto&p:h2)fprintf(stderr,"(%d,%d)x%d ",p.first.first,p.first.second,p.second);fprintf(stderr,"\n");}
 auto ev=[&](int*W,int it){int U[16];for(int d=1;d<=h;d++)U[d]=V(W[d]);double r=0;if(mode==0)return (double)inner(full,W,it*4)+inner(full,U,it*4);
   vector<double> a,b;for(int i=0;i<q;i++){a.push_back(inner(full^(1<<i),W,it));b.push_back(inner(full^(1<<i),U,it));}sort(a.rbegin(),a.rend());sort(b.rbegin(),b.rend());for(int i=0;i<mode;i++)r+=a[i]+b[i];return r/mode+.01*(inner(full,W,it)+inner(full,U,it));};
 double B=-1;int Bw[16];auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 while(el()<secs){int W[16];for(int d=1;d<=h;d++){int r=rnd()%5;W[d]=r<2?0:r<3?full:cl[rnd()%cl.size()];}double cur=ev(W,4000);int st=0;
  while(st<60&&el()<secs){int d=1+rnd()%h,o=W[d];W[d]=rnd()%5==0?(rnd()&1?0:full):cl[rnd()%cl.size()];double e=ev(W,4000);if(e>=cur){if(e>cur)st=0;cur=e;}else{W[d]=o;}st++;}
  double e=ev(W,30000);if(e>B){B=e;copy(W,W+16,Bw);printf("%.3f",B);for(int d=1;d<=h;d++)printf(" %d,%d",W[d],V(W[d]));printf("  |sizes");for(int d=1;d<=h;d++)printf(" %d/%d",__builtin_popcount(W[d]),__builtin_popcount(V(W[d])));puts("");fflush(stdout);}}
}
