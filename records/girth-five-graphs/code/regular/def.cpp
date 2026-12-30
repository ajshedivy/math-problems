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
int PK;pair<int,int> PC[3];
pair<int,int> pick(int u,int v){pair<int,int> c[3];int k=0;for(int i=0;i<d[u]&&!k;i++){int a=nb[u][i];if(A[a][v]){c[0]={u,a};c[1]={a,v};k=2;break;}for(int j=0;j<d[a];j++){int b=nb[a][j];if(b!=u&&A[b][v]){c[0]={u,a};c[1]={a,b};c[2]={b,v};k=3;break;}}}
 PK=k;for(int i=0;i<k;i++)PC[i]=c[i];return c[rnd()%k];}

int main(int c,char**v){ // def in n k seed secs outdir T0 T1 : anneal total degree deficit below k, excess allowed
 n=atoi(v[2]);int k=atoi(v[3]);u64 seed=atoll(v[4]);double secs=atof(v[5]);string out=v[6];double Ta=atof(v[7]),Tb=atof(v[8]);s0=seed*0x9E3779B97F4A7C15ull+1;s1=seed^0xD1B54A32D192ED03ull;for(int i=0;i<20;i++)rnd();
 vector<pair<int,int>> e;{ifstream f(v[1]);int a,b;while(f>>a>>b)e.push_back({a,b});}
 for(L*l:{&L0,&L1,&L2,&LE})l->init(N*N);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)L0.add(id(i,j));for(auto&p:e)addE(p.first,p.second);
 auto h=[&](int x)->double{return x<k?(k-x)*(1+.15*(k-x-1)):(x>k+1?.05*(x-k-1):0);};
 auto H=[&]{int s=0;for(int i=0;i<n;i++)s+=max(0,k-d[i]);return s;};int st=H(),best=st,E0=E;vector<int> bg=LE.v;double Tm=Ta;auto t0=chrono::steady_clock::now();u64 it=0;
 for(;;it++){if(!(it&1023)){double f=chrono::duration<double>(chrono::steady_clock::now()-t0).count()/secs;if(f>1)break;Tm=Ta*pow(Tb/Ta,f);}
  if(!(it&15)){int s=H();if(s<best){best=s;bg=LE.v;if(!s)break;}}
  if(L0.v.size()){int i=L0.v[rnd()%L0.v.size()];addE(i/N,i%N);continue;}
  int a,b;int r=rnd()%8;if(L1.v.empty()||L2.v.empty()){int i=LE.v[rnd()%LE.v.size()];delE(i/N,i%N);continue;}
  if(r<5){int x=L1.v[rnd()%L1.v.size()];a=x/N;b=x%N;if(d[a]>=k&&d[b]>=k&&rnd()%4)continue;}
  else if(r<7){int t=0;do a=rnd()%n;while(d[a]>=k&&++t<200);b=rnd()%n;if(a==b||A[a][b]||T[a][b]>2)continue;}
  else{int x=L2.v[rnd()%L2.v.size()];a=x/N;b=x%N;if(d[a]>=k&&d[b]>=k)continue;}
  int t=T[a][b];
  if(t==1){pick(a,b);double bd=1e9;int bi=0;double base=h(d[a]+1)-h(d[a])+h(d[b]+1)-h(d[b]);
   for(int i=0;i<PK;i++){int x=PC[i].first,y=PC[i].second;auto dd=[&](int z){int o=d[z]+(z==a||z==b);return h(o-1)-h(o);};double de=base+dd(x)+dd(y)+(rnd()%100)*1e-4;if(de<bd)bd=de,bi=i;}
   if(bd<=0.011||exp(-bd/Tm)>(rnd()>>11)*0x1p-53){auto p=PC[bi];delE(p.first,p.second);addE(a,b);}}
  else{ // two removals, performed then possibly undone
   double o=0;vector<pair<int,int>> rm;map<int,int> od;auto note=[&](int z){if(!od.count(z))od[z]=d[z];};note(a);note(b);
   while(T[a][b]){pick(a,b);int bi=0;double bd=1e9;for(int i=0;i<PK;i++){int x=PC[i].first,y=PC[i].second;double de=h(d[x]-1)-h(d[x])+h(d[y]-1)-h(d[y])+(rnd()%100)*1e-3;if(de<bd)bd=de,bi=i;}auto p=PC[bi];note(p.first);note(p.second);delE(p.first,p.second);rm.push_back(p);}
   addE(a,b);for(auto&z:od)o+=h(d[z.first])-h(z.second);
   if(!(o<=0||exp(-o/Tm)>(rnd()>>11)*0x1p-53)){delE(a,b);for(int i=rm.size()-1;i>=0;i--)addE(rm[i].first,rm[i].second);}}
 }
 if(best==0&&H()==0){auto t1=chrono::steady_clock::now();auto X=[&]{int s=0;for(int i=0;i<n;i++)s+=d[i]-k;return s;};int bx=X();vector<int> hub=LE.v;u64 j=0;
  auto lap=[&](){bool g=true;while(g){g=false;for(int x=0;x<n&&!g;x++)if(d[x]>k)for(int i=0;i<d[x];i++)if(d[nb[x][i]]>k){delE(x,nb[x][i]);g=true;break;}}};lap();bx=X();
  while(bx>0&&chrono::duration<double>(chrono::steady_clock::now()-t1).count()<secs)for(int z=0;z<1000&&bx>0;z++,j++){
   if(L1.v.empty())break;int x=L1.v[rnd()%L1.v.size()];int a=x/N,b=x%N;pick(a,b);int o=rnd()%PK,bi=-1;for(int q=0;q<PK;q++){int i=(o+q)%PK;int u=PC[i].first,w=PC[i].second;if(d[u]+(u==a||u==b)>k&&d[w]+(w==a||w==b)>k){bi=i;break;}}
   if(bi<0)continue;auto p=PC[bi];delE(p.first,p.second);addE(a,b);
   for(int t:{a,b,p.first,p.second})if(d[t]>k)for(int i=0;i<d[t];i++)if(d[nb[t][i]]>k){delE(t,nb[t][i]);break;}
   int y=X();if(y<bx){bx=y;}}
  printf("phase2 excess left %d after %llu\n",bx,j);
  if(bx==0){string g=out+"/REG_"+to_string(n)+"_"+to_string(k)+"_"+to_string(seed)+".txt";ofstream fo(g);for(int x:LE.v)fo<<x/N<<" "<<x%N<<"\n";printf("REGULAR %s edges %d\n",g.c_str(),E);}}
 {int s=H();if(s<best){best=s;bg=LE.v;}}
 string fn=out+"/"+to_string(n)+"_"+to_string(k)+"_d"+to_string(best)+"_"+to_string(seed)+".txt";ofstream fo(fn);for(int x:bg)fo<<x/N<<" "<<x%N<<"\n";
 printf("n %d k %d deficit %d -> %d edges %zu (start %d, need %d) it %llu\n",n,k,st,best,bg.size(),E0,n*k/2,it);}
