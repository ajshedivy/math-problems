// Plain (no symmetry) weighted local search polisher. usage: pol v k t init out secs seed
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned char u8;
static u64 s_[2]; static inline u64 rnd(){u64 a=s_[0],b=s_[1];s_[0]=b;a^=a<<23;s_[1]=a^b^(a>>18)^(b>>5);return s_[1]+b;} static inline unsigned ri(unsigned n){return ((rnd()>>32)*n)>>32;}
int v,k,t;unsigned B[65][10]; struct Bl{u8 p[16];}; vector<Bl> b;vector<u64> m; vector<int> cov;vector<unsigned> xr,w;vector<int> ul,up; vector<double> bks; vector<long> tabu;
vector<array<u8,8>> sub,tm1;
static void gen(int n,int r,vector<array<u8,8>>&V){vector<int>c(r);iota(c.begin(),c.end(),0);while(1){array<u8,8>a{};for(int i=0;i<r;i++)a[i]=c[i];V.push_back(a);int i=r-1;while(i>=0&&c[i]==n-r+i)i--;if(i<0)break;c[i]++;for(int j=i+1;j<r;j++)c[j]=c[j-1]+1;}}
static void unrank(unsigned r,u8*s){int n=v-1;for(int i=t;i>=1;i--){while(B[n][i]>r)n--;s[i-1]=n;r-=B[n][i];n--;}}
static inline void own(unsigned r,int id,double d){u8 s[8];unrank(r,s);for(int i=0;i<t;i++)bks[id*64+s[i]]+=d;}
static inline void inc(unsigned r,int id){int c=++cov[r];if(c==1){int p=up[r];ul[p]=ul.back();up[ul[p]]=p;ul.pop_back();up[r]=-1;own(r,id,w[r]);}else if(c==2)own(r,xr[r],-(double)w[r]);xr[r]^=id;}
static inline void dec(unsigned r,int id){int c=--cov[r];xr[r]^=id;if(c==0){up[r]=ul.size();ul.push_back(r);own(r,id,-(double)w[r]);}else if(c==1)own(r,xr[r],w[r]);}
static inline unsigned rk(const u8*p,const array<u8,8>&a){unsigned r=0;for(int i=0;i<t;i++)r+=B[p[a[i]]][i+1];return r;}
static void addb(int id){for(auto&a:sub)inc(rk(b[id].p,a),id);} static void delb(int id){for(auto&a:sub)dec(rk(b[id].p,a),id);}
static double loss(int id){double s=0;for(int i=0;i<k;i++)s+=bks[id*64+b[id].p[i]];return s/t;}
int main(int c,char**a){v=atoi(a[1]);k=atoi(a[2]);t=atoi(a[3]);double secs=atof(a[6]);s_[0]=atoll(a[7])*0x9e3779b97f4a7c15ULL+1;s_[1]=0xdeadbeef;for(int i=0;i<20;i++)rnd();
  for(int n=0;n<65;n++){B[n][0]=1;for(int r=1;r<10;r++)B[n][r]=n?B[n-1][r-1]+B[n-1][r]:0;} gen(k,t,sub);gen(k,t-1,tm1);
  FILE*f=fopen(a[4],"r");int x;vector<int>q;while(fscanf(f,"%d",&x)==1){q.push_back(x-1);if((int)q.size()==k){sort(q.begin(),q.end());Bl z;u64 M=0;for(int i=0;i<k;i++){z.p[i]=q[i];M|=1ULL<<q[i];}b.push_back(z);m.push_back(M);q.clear();}}fclose(f);
  unsigned N=B[v][t];cov.assign(N,0);xr.assign(N,0);w.assign(N,1);up.resize(N);for(unsigned r=0;r<N;r++){up[r]=r;ul.push_back(r);}bks.assign(b.size()*64,0);tabu.assign(b.size()*64,0);for(size_t i=0;i<b.size();i++)addb(i);
  printf("start %zu unc %zu\n",b.size(),ul.size()); auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  long it=0,best=LONG_MAX;int mu=1<<30; vector<pair<int,int>> cd;
  while(1){it++;if(!(it&255)&&el()>secs)break;
    if(ul.empty()){best=b.size();f=fopen(a[5],"w");for(auto&z:b){for(int i=0;i<k;i++)fprintf(f,"%d ",z.p[i]+1);fputc('\n',f);}fclose(f);printf("%ld at %.1f it %ld\n",best,el(),it);fflush(stdout);
      int bi=0;double bl=1e300;for(size_t i=0;i<b.size();i++){double l=loss(i);if(l<bl||(l==bl&&(rnd()&1))){bl=l;bi=i;}} // remove bi; relabel last block as bi
      delb(bi);int L=b.size()-1;if(bi!=L){delb(L);b[bi]=b[L];m[bi]=m[L];}b.pop_back();m.pop_back();for(int i=0;i<64;i++){bks[bi*64+i]=0;tabu[bi*64+i]=0;}if(bi!=L)addb(bi);mu=1<<30;continue;}
    unsigned o=ul[ri(ul.size())];for(int r=0;r<3;r++){unsigned z=ul[ri(ul.size())];if(w[z]>w[o])o=z;} u8 T[8];unrank(o,T);u64 M=0;for(int i=0;i<t;i++)M|=1ULL<<T[i];
    cd.clear();for(size_t i=0;i<b.size();i++){u64 d=M&~m[i];if(d&&!(d&(d-1)))cd.push_back({(int)i,__builtin_ctzll(d)});}
    double bs=-1e300;int bi=-1,bx=0,by=0;double gx[16];
    for(auto&e:cd){int i=e.first,y=e.second;const u8*p=b[i].p;bool tb=tabu[i*64+y]>it;int yi=0;while(yi<k&&p[yi]<y)yi++;double G=0;for(int j=0;j<k;j++)gx[j]=0;
      for(auto&s:tm1){unsigned r=B[y][1];int j=0;r=0;for(;j<t-1&&s[j]<yi;j++)r+=B[p[s[j]]][j+1];r+=B[y][j+1];for(;j<t-1;j++)r+=B[p[s[j]]][j+2];if(!cov[r]){double W=w[r];G+=W;for(int h=0;h<t-1;h++)gx[s[h]]+=W;}}
      for(int j=0;j<k;j++){if(M>>p[j]&1)continue;double s=G-gx[j]-bks[i*64+p[j]]+(rnd()&255)*0.001;if(tb)s-=1e9;if(s>bs){bs=s;bi=i;bx=j;by=y;}}}
    if(bi>=0){u8 ox=b[bi].p[bx];Bl nb;int n=0;bool pl=false;for(int j=0;j<k;j++){if(j==bx)continue;if(!pl&&b[bi].p[j]>by){nb.p[n++]=by;pl=true;}nb.p[n++]=b[bi].p[j];}if(!pl)nb.p[n++]=by;int py=0;while(nb.p[py]!=by)py++;
      for(auto&s:sub){bool h=false;for(int i=0;i<t;i++)h|=s[i]==bx;if(h)dec(rk(b[bi].p,s),bi);}for(auto&s:sub){bool h=false;for(int i=0;i<t;i++)h|=s[i]==py;if(h)inc(rk(nb.p,s),bi);}
      b[bi]=nb;m[bi]^=(1ULL<<ox)|(1ULL<<by);tabu[bi*64+ox]=it+4+ri(6);}
    for(int z:ul)w[z]++; mu=min(mu,(int)ul.size());}
  printf("BEST %ld it %ld minunc %d\n",best,it,mu);}
