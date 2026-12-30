// asymmetric plateau search: keeps girth>=5; T[u][v]=#paths of length 2 or 3; swap on T=1 pairs, add on T=0
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;typedef unsigned short us;
static u64 s0,s1; static inline u64 rnd(){u64 a=s0,b=s1;s0=b;a^=a<<23;s1=a^b^(a>>17)^(b>>26);return s1+b;}
const int N=256; int n,E=0; us T[N][N]; bool A[N][N],FZ[N][N],BL[N][N]; int nb[N][64],d[N]; 
struct L{vector<int> v;vector<int> pos;void init(int k){pos.assign(k,-1);}void add(int x){pos[x]=v.size();v.push_back(x);}void rem(int x){int p=pos[x];if(p<0)return;int y=v.back();v[p]=y;pos[y]=p;v.pop_back();pos[x]=-1;}} L0,L1,L2,LE;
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
int main(int c,char**v){ // in n outn seed secs p2 outdir
 string in=v[1];int n0=atoi(v[2]);n=atoi(v[3]);u64 seed=atoll(v[4]);double secs=atof(v[5]),p2=atof(v[6]);string out=v[7];
 s0=seed*0x9E3779B97F4A7C15ull+1;s1=seed^0xD1B54A32D192ED03ull;for(int i=0;i<20;i++)rnd();
 vector<pair<int,int>> e;{ifstream f(in);int a,b;while(f>>a>>b)e.push_back({a,b});}
 // resize: delete random low-degree vertices, or leave new isolated ones
 vector<int> mp(max(n0,n));vector<bool> dead(n0,false);for(int r=n0;r>n;r--){vector<int> g(n0,0);for(auto&p:e)if(!dead[p.first]&&!dead[p.second])g[p.first]++,g[p.second]++;int b=-1;double bv=1e9;for(int i=0;i<n0;i++)if(!dead[i]){double x=g[i]+(rnd()%1000)*1.5e-3;if(x<bv)bv=x,b=i;}dead[b]=true;}
 int k=0;for(int i=0;i<n0;i++)if(!dead[i])mp[i]=k++;
 for(L*l:{&L0,&L1,&L2,&LE})l->init(N*N);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)L0.add(id(i,j));
 for(auto&p:e)if(!dead[p.first]&&!dead[p.second]){int a=mp[p.first],b=mp[p.second];if(T[a][b]==0&&!A[a][b])addE(a,b);}
 if(c>8){for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){if(A[a][b])FZ[a][b]=FZ[b][a]=1;else if(T[a][b]){BL[a][b]=BL[b][a]=1;int i=id(a,b);L0.rem(i);L1.rem(i);L2.rem(i);}}
  vector<int> k2;for(int x:LE.v)if(!FZ[x/N][x%N])k2.push_back(x);LE.v.clear();fill(LE.pos.begin(),LE.pos.end(),-1);}
 if(c>9){ifstream f(v[9]);int a,b;while(f>>a>>b)if(!BL[a][b]&&T[a][b]==0&&!A[a][b])addE(a,b);}
 int start=E,best=0;vector<int> bg;auto t0=chrono::steady_clock::now();u64 it=0,last=0;int fails=0;
 auto toG=[&](vector<int>&g){vector<int> cur=LE.v;set<int> S(g.begin(),g.end());for(int x:cur)if(!S.count(x))delE(x/N,x%N);for(int x:g)if(!A[x/N][x%N])addE(x/N,x%N);};
 for(;;it++){ if(!(it&1023)&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>secs)break; now=it;
  if(L0.v.size()){int i=L0.v[rnd()%L0.v.size()];addE(i/N,i%N);continue;}
  if(E>best){best=E;bg=LE.v;last=it;fails=0;}else if(E==best&&!(it&255)){bg=LE.v;}
  if(E<best-4||(it-last>400000&&E<best)){toG(bg);last=it;continue;}
  bool two=(rnd()>>11)*0x1p-53<p2; L&l=(two&&L2.v.size())||!L1.v.size()?L2:L1; if(!l.v.size()){int i=LE.v[rnd()%LE.v.size()];delE(i/N,i%N);continue;}
  int i=l.v[rnd()%l.v.size()];for(int t=0;t<4&&tabuE[i]>now;t++)i=l.v[rnd()%l.v.size()];int a=i/N,b=i%N;while(T[a][b]){auto p=pick(a,b);delE(p.first,p.second);tabuE[id(p.first,p.second)]=now+5+rnd()%20;}addE(a,b);
 }
 if(E>best){best=E;bg=LE.v;}
 char buf[200];sprintf(buf,"%d %d start=%d it=%llu\n",n,best,start,it);fputs(buf,stdout);
 ofstream fo(out+"/"+to_string(n)+"_"+to_string(best)+"_F"+to_string(seed)+".txt");for(int x:bg)fo<<x/N<<" "<<x%N<<"\n";for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(FZ[a][b])fo<<a<<" "<<b<<"\n";
}
