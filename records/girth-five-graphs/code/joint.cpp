// asymmetric plateau search: keeps girth>=5; T[u][v]=#paths of length 2 or 3; swap on T=1 pairs, add on T=0
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;typedef unsigned short us;
static u64 s0,s1; static inline u64 rnd(){u64 a=s0,b=s1;s0=b;a^=a<<23;s1=a^b^(a>>17)^(b>>26);return s1+b;}
const int N=256; int n,E=0; us T[N][N]; bool A[N][N],FZ[N][N],BL[N][N]; int nb[N][64],d[N]; 
struct L{vector<int> v;vector<int> pos;void init(int k){pos.assign(k,-1);v.clear();}void add(int x){pos[x]=v.size();v.push_back(x);}void rem(int x){int p=pos[x];if(p<0)return;int y=v.back();v[p]=y;pos[y]=p;v.pop_back();pos[x]=-1;}} L0,L1,L2,LE;
inline int id(int a,int b){return a<b?a*N+b:b*N+a;}
inline void chg(int a,int b,int dl){ if(a==b)return; int o=T[a][b],w=o+dl;T[a][b]=T[b][a]=w; if(A[a][b]||BL[a][b])return;int i=id(a,b);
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
pair<int,int> pick(int u,int v){pair<int,int> c[3];int k=0;for(int i=0;i<d[u]&&!k;i++){int a=nb[u][i];if(A[a][v]){c[0]={u,a};c[1]={a,v};k=2;break;}for(int j=0;j<d[a];j++){int b=nb[a][j];if(b!=u&&A[b][v]){c[0]={u,a};c[1]={a,b};c[2]={b,v};k=3;break;}}}
 pair<int,int> g[3];int m=0;for(int i=0;i<k;i++)if(!FZ[c[i].first][c[i].second])g[m++]=c[i];if(!m){fprintf(stderr,"frozen path\n");exit(1);}return g[rnd()%m];}

int q,A_,B_,M;vector<vector<int>> pn;double ex[16];
vector<int> solve(const vector<char>&k,const vector<int>&inner,long iters,int&tot){ // returns best inner edge list
 memset(T,0,sizeof T);memset(A,0,sizeof A);memset(FZ,0,sizeof FZ);memset(BL,0,sizeof BL);memset(d,0,sizeof d);E=0;now=0;memset(tabuE,0,sizeof tabuE);
 for(L*l:{&L0,&L1,&L2,&LE})l->init(N*N);
 for(int u=0;u<A_*q;u++)if(k[u])for(int w:pn[u])if(k[w])addE(u,w);
 for(L*l:{&L0,&L1,&L2,&LE})l->init(N*N);
 for(int a=0;a<M;a++)for(int b=a+1;b<M;b++){if(!k[a]||!k[b]||T[a][b])BL[a][b]=BL[b][a]=1;if(A[a][b])FZ[a][b]=FZ[b][a]=1,BL[a][b]=BL[b][a]=0;else if(!BL[a][b])L0.add(id(a,b));}
 int cross=E;for(int x:inner){int a=x/N,b=x%N;if(!BL[a][b]&&!A[a][b]&&!T[a][b])addE(a,b);}
 int best=0;vector<int> bg;long last=0;
 auto toG=[&](vector<int>&g){vector<int> cur=LE.v;set<int> S(g.begin(),g.end());for(int x:cur)if(!S.count(x))delE(x/N,x%N);for(int x:g)if(!A[x/N][x%N])addE(x/N,x%N);};
 for(long it=0;it-last<iters;it++){now=it;
  if(L0.v.size()){int i=L0.v[rnd()%L0.v.size()];addE(i/N,i%N);continue;}
  if(E>best){best=E;bg=LE.v;last=it;}else if(E==best&&!(it&255))bg=LE.v;
  if(E<best-4){toG(bg);continue;}
  bool two=(rnd()>>11)*0x1p-53<0.003;L&l=(two&&L2.v.size())||!L1.v.size()?L2:L1;if(!l.v.size()){if(!LE.v.size())break;int i=LE.v[rnd()%LE.v.size()];delE(i/N,i%N);continue;}
  int i=l.v[rnd()%l.v.size()];for(int t=0;t<4&&tabuE[i]>now;t++)i=l.v[rnd()%l.v.size()];int a=i/N,b=i%N;while(T[a][b]){auto p=pick(a,b);delE(p.first,p.second);tabuE[id(p.first,p.second)]=now+5+rnd()%20;}addE(a,b);}
 tot=best;return bg;}
int main(int c,char**v){ // q n seed secs v10 v11 outdir temp iters
 q=atoi(v[1]);int nn=atoi(v[2]);u64 seed=atoll(v[3]);double secs=atof(v[4]);string out=v[7];double temp=atof(v[8]);long IT=atol(v[9]);
 double e0[]={0,0,1,2,3,5,6,8,10,12,atof(v[5]),atof(v[6]),17,19};copy(e0,e0+14,ex);
 A_=B_=q;M=2*q*q;n=M;pn.assign(M,{});s0=seed*0x9E3779B97F4A7C15ull+1;s1=seed^0xD1B54A32D192ED03ull;for(int i=0;i<20;i++)rnd();
 {ifstream g(string("biaf_")+v[1]+".txt");int p,l;while(g>>p>>l){pn[p].push_back(l);pn[l].push_back(p);}}
 vector<char> k(M,1),bk;vector<int> sz(2*q,q),dg(M,0);for(int i=0;i<M-nn;i++){int bl=i%(2*q),u;do u=bl*q+rnd()%q;while(!k[u]);k[u]=0;sz[bl]--;}
 for(int u=0;u<M;u++)for(int w:pn[u])dg[u]+=k[w];
 auto delta=[&](int u,int w){int a=u/q,b=w/q;double de=0;if(a!=b)de=ex[sz[a]-1]-ex[sz[a]]+ex[sz[b]+1]-ex[sz[b]];int adj=0;for(int z:pn[u])adj|=z==w;return de+dg[w]-adj-dg[u];};
 auto mv=[&](int u,int w){k[u]=0;k[w]=1;sz[u/q]--;sz[w/q]++;for(int z:pn[u])dg[z]--;for(int z:pn[w])dg[z]++;};
 auto prop=[&](int&u,int&w){do{u=rnd()%M;w=rnd()%4?u/q*q+rnd()%q:rnd()%M;}while(!k[u]||k[w]);};
 double S=0,bS=0;bk=k;const long PI=8000000;for(long t=0;t<PI;t++){double Tm=1.2*pow(.1,(double)t/PI);int u,w;prop(u,w);double de=delta(u,w);if(de>=0||exp(de/Tm)>(rnd()>>11)*0x1p-53){mv(u,w);S+=de;if(S>bS+1e-9){bS=S;bk=k;}}}
 k=bk;fill(sz.begin(),sz.end(),0);fill(dg.begin(),dg.end(),0);for(int u=0;u<M;u++){sz[u/q]+=k[u];for(int w:pn[u])dg[u]+=k[w];}
 int cur,best;auto t0=chrono::steady_clock::now();auto in=solve(k,{},IT*10,cur);best=cur;int first=cur;long mvs=0,acc=0;
 auto save=[&](){ofstream fo(out+"/"+to_string(nn)+"_"+to_string(best)+"_D"+to_string(seed)+".txt");vector<int> id2(M,-1);int j=0;for(int u=0;u<M;u++)if(k[u])id2[u]=j++;for(int u=0;u<q*q;u++)if(k[u])for(int w:pn[u])if(k[w])fo<<id2[u]<<" "<<id2[w]<<"\n";for(int x:in)fo<<id2[x/N]<<" "<<id2[x%N]<<"\n";};
 string old;save();
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){
  int r=1+(rnd()%3==0);vector<pair<int,int>> ms;double tot=0;for(int i=0;i<r;i++){int u,w;prop(u,w);tot+=delta(u,w);mv(u,w);ms.push_back({u,w});}
  auto undo=[&](){for(int i=r-1;i>=0;i--)mv(ms[i].second,ms[i].first);};
  if(tot<-1.8-(rnd()%1000)*.001){undo();continue;}
  int e;auto g=solve(k,in,IT,e);mvs++;
  if(e>=cur||exp((e-cur)/temp)>(rnd()>>11)*0x1p-53){cur=e;in=g;acc++;if(cur>best){remove((out+"/"+to_string(nn)+"_"+to_string(best)+"_D"+to_string(seed)+".txt").c_str());best=cur;save();}}
  else undo();}
 printf("%d first %d best %d cur %d moves %ld acc %ld s%llu\n",nn,first,best,cur,mvs,acc,seed);}
