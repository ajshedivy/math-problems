// Lottery (v,k,t,m) weighted local search without symmetry. usage: lpol v k t m in out secs seed
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u64;
static u64 s0=1,s1=2;static inline u64 rnd(){u64 a=s0,b=s1;s0=b;a^=a<<23;s1=a^b^(a>>18)^(b>>5);return s1+b;}static inline unsigned ri(unsigned n){return ((rnd()>>32)*n)>>32;}
int v,k,t,m;unsigned B[70][20];vector<unsigned> T0;vector<vector<unsigned>> T1,T2,T3;const int H=12;const u64 HM=(1<<H)-1;
static inline unsigned rk(u64 M){unsigned a=M&HM,b=M>>H&HM,c=M>>(2*H)&HM,d=M>>(3*H);int p=__builtin_popcount(a),q=p+__builtin_popcount(b);unsigned r=T0[a]+T1[p][b]+T2[q][c];if(d)r+=T3[q+__builtin_popcount(c)][d];return r;}
vector<u64> b;vector<int> cov;vector<unsigned> w;vector<int> up;vector<u64> ul;
static inline void inc(u64 M){unsigned r=rk(M);if(cov[r]++==0){int p=up[r];ul[p]=ul.back();up[rk(ul[p])]=p;ul.pop_back();up[r]=-1;}}
static inline void dec(u64 M){unsigned r=rk(M);if(--cov[r]==0){up[r]=ul.size();ul.push_back(M);}}
// all masks of size r inside set P
static void subs(u64 P,int r,vector<u64>&o){o.clear();int p[64],n=0;for(u64 x=P;x;x&=x-1)p[n++]=__builtin_ctzll(x);if(r>n||r<0)return;if(r==0){o.push_back(0);return;}int c[20];for(int i=0;i<r;i++)c[i]=i;while(1){u64 z=0;for(int i=0;i<r;i++)z|=1ULL<<p[c[i]];o.push_back(z);int i=r-1;while(i>=0&&c[i]==n-r+i)i--;if(i<0)break;c[i]++;for(int j=i+1;j<r;j++)c[j]=c[j-1]+1;}}
u64 V;vector<u64> SA,RA,SB;
template<class F>static void hits(u64 Bk,F f){static vector<u64>S,R;for(int h=t;h<=min(k,m);h++){subs(Bk,h,S);subs(V&~Bk,m-h,R);for(u64 s:S)for(u64 r:R)f(s|r);}}
static double loss(u64 Bk){double L=0;hits(Bk,[&](u64 M){unsigned r=rk(M);if(cov[r]==1)L+=w[r];});return L;}
int main(int c,char**a){v=atoi(a[1]);k=atoi(a[2]);t=atoi(a[3]);m=atoi(a[4]);double secs=atof(a[7]);s0=atoll(a[8])*0x9e3779b97f4a7c15ULL+1;for(int i=0;i<20;i++)rnd();V=(1ULL<<v)-1;
 for(int n=0;n<70;n++){B[n][0]=1;for(int r=1;r<20;r++)B[n][r]=n?B[n-1][r-1]+B[n-1][r]:0;}
 auto tab=[&](int off,int p){vector<unsigned>x(1<<H);for(int M=0;M<(1<<H);M++){unsigned r=0;int q=p;for(int i=0;i<H;i++)if(M>>i&1){q++;if(q<20&&off+i<70)r+=B[off+i][q];}x[M]=r;}return x;};T0=tab(0,0);for(int p=0;p<=m;p++){T1.push_back(tab(H,p));T2.push_back(tab(2*H,p));T3.push_back(tab(3*H,p));}
 FILE*f=fopen(a[5],"r");int x,n=0;u64 z=0;while(fscanf(f,"%d",&x)==1){z|=1ULL<<(x-1);if(++n==k){b.push_back(z);z=0;n=0;}}fclose(f);
 unsigned N=B[v][m];cov.assign(N,0);w.assign(N,1);up.assign(N,-1);{vector<u64> all;subs(V,m,all);for(u64 M:all){up[rk(M)]=ul.size();ul.push_back(M);}}
 for(u64 B_:b)hits(B_,[&](u64 M){inc(M);});printf("start %zu unmet %zu\n",b.size(),ul.size());
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};long it=0,best=LONG_MAX;int mu=1<<30;map<pair<u64,int>,long> tb;vector<array<int,2>> cd;vector<u64>S,R,S1;
 while(1){it++;if(!(it&31)&&el()>secs)break;
  if(ul.empty()){best=b.size();f=fopen(a[6],"w");for(u64 q:b){for(int i=0;i<v;i++)if(q>>i&1)fprintf(f,"%d ",i+1);fputc('\n',f);}fclose(f);printf("%ld at %.1f it %ld\n",best,el(),it);fflush(stdout);
   int bi=0;double bl=1e300;for(size_t i=0;i<b.size();i++){double l=loss(b[i]);if(l<bl||(l==bl&&(rnd()&1))){bl=l;bi=i;}}u64 q=b[bi];b[bi]=b.back();b.pop_back();hits(q,[&](u64 M){dec(M);});mu=1<<30;tb.clear();continue;}
  u64 M=ul[ri(ul.size())];for(int r=0;r<3;r++){u64 q=ul[ri(ul.size())];if(w[rk(q)]>w[rk(M)])M=q;}
  cd.clear();for(size_t i=0;i<b.size();i++)if(__builtin_popcountll(b[i]&M)==t-1)for(u64 y=M&~b[i];y;y&=y-1)cd.push_back({(int)i,__builtin_ctzll(y)});
  int cap=24;if((int)cd.size()>cap){for(int i=0;i<cap;i++)swap(cd[i],cd[i+ri(cd.size()-i)]);cd.resize(cap);}
  double bs=-1e300;int bi=-1,bx=0,by=0;double gx[64],lx[64];
  for(auto&e:cd){u64 Q=b[e[0]];int y=e[1];double G=0;for(u64 q=Q;q;q&=q-1){int i=__builtin_ctzll(q);gx[i]=lx[i]=0;}
   subs(V&~Q&~(1ULL<<y),m-t,R);subs(Q,t-1,S1);subs(Q,t,S);
   for(u64 s:S1)for(u64 r:R){unsigned z=rk(s|r|1ULL<<y);if(!cov[z]){G+=w[z];for(u64 q=s;q;q&=q-1)gx[__builtin_ctzll(q)]+=w[z];}}
   for(u64 s:S)for(u64 r:R){unsigned z=rk(s|r);if(cov[z]==1)for(u64 q=s;q;q&=q-1)lx[__builtin_ctzll(q)]+=w[z];}
   for(u64 q=Q&~M;q;q&=q-1){int i=__builtin_ctzll(q);double sc=G-gx[i]-lx[i]+(rnd()&255)*0.001;auto T=tb.find({(Q^(1ULL<<i))|1ULL<<y,0});if(T!=tb.end()&&T->second>it)sc-=1e9;if(sc>bs){bs=sc;bi=e[0];bx=i;by=y;}}}
  if(bi>=0){u64 Q=b[bi],q=(Q^(1ULL<<bx))|1ULL<<by;tb[{Q,0}]=it+20;if(tb.size()>5000)tb.clear();
   subs(V&~Q&~(1ULL<<by),m-t,R);u64 K=Q&~(1ULL<<bx);subs(K,t-1,S1);for(u64 s:S1)for(u64 r:R){inc(s|r|1ULL<<by);}for(u64 s:S1)for(u64 r:R){dec(s|r|1ULL<<bx);}b[bi]=q;}
  for(u64 q:ul)w[rk(q)]++;mu=min(mu,(int)ul.size());}
 printf("BEST %ld it %ld minunmet %d\n",best,it,mu);}
