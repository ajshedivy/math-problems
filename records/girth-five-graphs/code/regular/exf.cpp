// asymmetric plateau search: keeps girth>=5; T[u][v]=#paths of length 2 or 3; swap on T=1 pairs, add on T=0
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;typedef unsigned short us;
static u64 s0,s1; static inline u64 rnd(){u64 a=s0,b=s1;s0=b;a^=a<<23;s1=a^b^(a>>17)^(b>>26);return s1+b;}
const int N=256; int n,E=0; us T[N][N]; bool A[N][N]; int nb[N][64],d[N]; 
struct L{vector<int> v;vector<int> pos;void init(int k){pos.assign(k,-1);}void add(int x){pos[x]=v.size();v.push_back(x);}void rem(int x){int p=pos[x];if(p<0)return;int y=v.back();v[p]=y;pos[y]=p;v.pop_back();pos[x]=-1;}} L0,L1,L2,LE;
inline int id(int a,int b){return a<b?a*N+b:b*N+a;}
inline void chg(int a,int b,int dl){ if(a==b)return; int o=T[a][b],w=o+dl;T[a][b]=T[b][a]=w; if(A[a][b])return;int i=id(a,b);
 if(o<=2){(o==0?L0:o==1?L1:L2).rem(i);} if(w<=2)(w==0?L0:w==1?L1:L2).add(i);}
inline void upd(int u,int v,int s){ // edge uv not in lists nb while called; 
 for(int i=0;i<d[v];i++){int x=nb[v][i];chg(u,x,s);for(int j=0;j<d[x];j++)if(nb[x][j]!=v)chg(u,nb[x][j],s);}
 for(int i=0;i<d[u];i++){int x=nb[u][i];chg(v,x,s);for(int j=0;j<d[x];j++)if(nb[x][j]!=u)chg(v,nb[x][j],s);}
 for(int i=0;i<d[u];i++)for(int j=0;j<d[v];j++)chg(nb[u][i],nb[v][j],s);}
void addE(int u,int v){upd(u,v,1);int i=id(u,v),t=T[u][v];if(t<=2)(t==0?L0:t==1?L1:L2).rem(i);A[u][v]=A[v][u]=1;nb[u][d[u]++]=v;nb[v][d[v]++]=u;LE.add(i);E++;}
void delE(int u,int v){for(int i=0;i<d[u];i++)if(nb[u][i]==v){nb[u][i]=nb[u][--d[u]];break;}for(int i=0;i<d[v];i++)if(nb[v][i]==u){nb[v][i]=nb[v][--d[v]];break;}
 A[u][v]=A[v][u]=0;int i=id(u,v),t=T[u][v];LE.rem(i);if(t<=2)(t==0?L0:t==1?L1:L2).add(i);upd(u,v,-1);E--;}
// remove a random edge on some short path u..v
int tabuE[N*N];int now=0;
int PK;pair<int,int> PC[3];bool FR[N][N];bool frz=false;
pair<int,int> pick(int u,int v){pair<int,int> c[3];int k=0;for(int i=0;i<d[u]&&!k;i++){int a=nb[u][i];if(A[a][v]){c[0]={u,a};c[1]={a,v};k=2;break;}for(int j=0;j<d[a];j++){int b=nb[a][j];if(b!=u&&A[b][v]){c[0]={u,a};c[1]={a,b};c[2]={b,v};k=3;break;}}}
 PK=k;for(int i=0;i<k;i++)PC[i]=c[i];return c[rnd()%k];}

int main(int c,char**v){ // ex in n k seed secs outdir T0 T1 c0 c1 : anneal deficit + c*excess to a k-regular graph
 n=atoi(v[2]);int k=atoi(v[3]);u64 seed=atoll(v[4]);double secs=atof(v[5]);string out=v[6];double Ta=atof(v[7]),Tb=atof(v[8]),ca=atof(v[9]),cb=atof(v[10]);s0=seed*0x9E3779B97F4A7C15ull+1;s1=seed^0xD1B54A32D192ED03ull;for(int i=0;i<20;i++)rnd();
 vector<pair<int,int>> e;{ifstream f(v[1]);int a,b;while(f>>a>>b)e.push_back({a,b});}
 for(L*l:{&L0,&L1,&L2,&LE})l->init(N*N);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)L0.add(id(i,j));for(auto&p:e)addE(p.first,p.second);
 double ff=0;if(c>12){ifstream f(v[11]);int a,b;while(f>>a>>b)FR[a][b]=FR[b][a]=1;ff=atof(v[12]);frz=true;}
 double C=ca,Tm=Ta;auto h=[&](int x)->double{return x<k?(k-x)*(1+.15*(k-x-1)):C*(x-k)*(1+.1*(x-k-1));};
 int best=1e9;vector<int> bg;auto t0=chrono::steady_clock::now();u64 it=0;int bd0=0,bx0=0;
 auto acc=[&](double de){return de<=1e-9||exp(-de/Tm)>(rnd()>>11)*0x1p-53;};
 for(;;it++){if(!(it&1023)){double f=chrono::duration<double>(chrono::steady_clock::now()-t0).count()/secs;if(f>1)break;if(frz&&f>ff)frz=false;double f2=ff>0?(f<ff?f/ff:(f-ff)/(1-ff)*.5+.5):f;Tm=Ta*pow(Tb/Ta,f2);if(ff>0){C=ca+(cb-ca)*min(1.,(f<ff?f/ff:1.)*1.2);}if(ff<=0)C=ca+(cb-ca)*min(1.,f*1.3);}
  if(!(it&15)){int D=0,X=0;for(int i=0;i<n;i++)if(d[i]<k)D+=k-d[i];else X+=d[i]-k;if(D+X<best){best=D+X;bd0=D;bx0=X;bg=LE.v;if(!best)break;}}
  int r=rnd()%16;
  if(r==0){int i=LE.v[rnd()%LE.v.size()];int a=i/N,b=i%N;if(frz&&FR[a][b])continue;if(d[a]<=k&&d[b]<=k)continue;double de=h(d[a]-1)-h(d[a])+h(d[b]-1)-h(d[b]);if(acc(de))delE(a,b);continue;}
  if(r==1){int u=rnd()%n;for(int t=0;t<50&&d[u]<=k;t++)u=rnd()%n;for(int i=0;i<d[u];i++)if(d[nb[u][i]]>k&&d[u]>k&&!(frz&&FR[u][nb[u][i]])){if(acc(-2*C))delE(u,nb[u][i]);break;}continue;}
  if(r<4){if(L0.v.empty())continue;int i=L0.v[rnd()%L0.v.size()];int a=i/N,b=i%N;double de=h(d[a]+1)-h(d[a])+h(d[b]+1)-h(d[b]);if(acc(de))addE(a,b);continue;}
  int a,b;if(L1.v.empty()||L2.v.empty())continue;
  if(r<11){int x=L1.v[rnd()%L1.v.size()];a=x/N;b=x%N;}
  else if(r<15){int t=0;do a=rnd()%n;while(d[a]>=k&&++t<200);b=rnd()%n;if(a==b||A[a][b]||T[a][b]>2)continue;}
  else{int x=L2.v[rnd()%L2.v.size()];a=x/N;b=x%N;if(d[a]>=k&&d[b]>=k)continue;}
  int t=T[a][b];
  if(t==0&&d[a]<k&&d[b]>=k){int w=nb[b][rnd()%d[b]];if(frz&&FR[b][w])continue;double de=h(d[a]+1)-h(d[a])+h(d[w]-1)-h(d[w]);if(acc(de)){delE(b,w);addE(a,b);}continue;}
  if(t==1){pick(a,b);double bd=1e9;int bi=0;double base=h(d[a]+1)-h(d[a])+h(d[b]+1)-h(d[b]);
   for(int i=0;i<PK;i++){int x=PC[i].first,y=PC[i].second;if(frz&&FR[x][y])continue;auto dd=[&](int z){int o=d[z]+(z==a||z==b);return h(o-1)-h(o);};double de=base+dd(x)+dd(y)+(rnd()%100)*1e-6;if(de<bd)bd=de,bi=i;}
   if(bd<1e8&&acc(bd-1e-4)){auto p=PC[bi];delE(p.first,p.second);addE(a,b);}}
  else{double o=0;vector<pair<int,int>> rm;map<int,int> od;auto note=[&](int z){if(!od.count(z))od[z]=d[z];};note(a);note(b);
   bool dead=false;while(T[a][b]){pick(a,b);int bi=0;double bd=1e9;for(int i=0;i<PK;i++){int x=PC[i].first,y=PC[i].second;if(frz&&FR[x][y])continue;double de=h(d[x]-1)-h(d[x])+h(d[y]-1)-h(d[y])+(rnd()%100)*1e-3;if(de<bd)bd=de,bi=i;}if(bd>1e8){dead=true;break;}auto p=PC[bi];note(p.first);note(p.second);delE(p.first,p.second);rm.push_back(p);}
   if(dead){for(int i=rm.size()-1;i>=0;i--)addE(rm[i].first,rm[i].second);continue;}
   addE(a,b);for(auto&z:od)o+=h(d[z.first])-h(z.second);
   if(!acc(o)){delE(a,b);for(int i=rm.size()-1;i>=0;i--)addE(rm[i].first,rm[i].second);}}
 }
 string fn=out+"/"+(best?"X":"REG")+"_"+to_string(n)+"_"+to_string(k)+"_"+to_string(best)+"_"+to_string(seed)+".txt";ofstream fo(fn);for(int x:bg)fo<<x/N<<" "<<x%N<<"\n";
 printf("n %d k %d best %d (deficit %d excess %d) edges %zu it %llu %s\n",n,k,best,bd0,bx0,bg.size(),it,best?"":"*** REGULAR");}
