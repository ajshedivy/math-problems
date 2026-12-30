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

static int q,A_,B_,M;static vector<vector<int>> pn;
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
vector<vector<int>> ad;vector<int> ng;
typedef vector<pair<int,int>> G;
G inner(int mask,const vector<char>&ok,int iters){ // max girth-5 subgraph on residues in mask, differences allowed by ok
 vector<pair<int,int>> P;for(int a=0;a<q;a++)for(int b=a+1;b<q;b++)if(mask>>a&1&&mask>>b&1&&ok[ad[a][ng[b]]])P.push_back({a,b});
 vector<int> nb(q,0);G best;int m=0;auto tog=[&](int a,int b){nb[a]^=1<<b;nb[b]^=1<<a;};if(P.empty())return best;
 for(int it=0;it<iters;it++){auto [a,b]=P[rnd()%P.size()];if(nb[a]>>b&1)continue;vector<pair<int,int>> rem;bool good=true;
  for(;;){pair<int,int> c[3];int k=0;int w=nb[a]&nb[b];if(w){int x=__builtin_ctz(w);c[0]={a,x};c[1]={x,b};k=2;}else for(int t=nb[a];t&&!k;t&=t-1){int x=__builtin_ctz(t);int z=nb[x]&nb[b]&~(1<<a);if(z){int y=__builtin_ctz(z);c[0]={a,x};c[1]={x,y};c[2]={y,b};k=3;}}
   if(!k)break;auto e=c[rnd()%k];tog(e.first,e.second);m--;rem.push_back(e);if(rem.size()>1&&rnd()%40){good=false;break;}}
  if(!good){for(auto&e:rem)tog(e.first,e.second),m++;continue;}
  tog(a,b);m++;if(m>(int)best.size()){best.clear();for(int x=0;x<q;x++)for(int y=x+1;y<q;y++)if(nb[x]>>y&1)best.push_back({x,y});}}
 return best;}
int main(int c,char**v){q=atoi(v[1]);int nn=atoi(v[2]);u64 seed=atoll(v[3]);long IT=atol(v[4]);string out=v[5];int D=atoi(v[6]);double bonus=atof(v[7]);int A=c>9?atoi(v[8]):q,B=c>9?atoi(v[9]):q;
 s0=seed*0x9E3779B97F4A7C15ull+1;s1=seed^0xD1B54A32D192ED03ull;for(int i=0;i<20;i++)rnd();
 int p=q,e=1;if(q==8)p=2,e=3;if(q==9)p=3,e=2;ad.assign(q,vector<int>(q));ng.assign(q,0);
 for(int a=0;a<q;a++)for(int b=0;b<q;b++){int r=0,w=1,x=a,y=b;for(int i=0;i<e;i++){r+=(x%p+y%p)%p*w;w*=p;x/=p;y/=p;}ad[a][b]=r;if(!r)ng[a]=b;}
 vector<int> cls;for(int d=1;d<q;d++)if(d<=ng[d])cls.push_back(d);
 vector<char> ok[2];ok[0].assign(q,0);ok[1].assign(q,0);for(int i=0;i<(int)cls.size();i++){int s=(D>>i&1)?0:1;ok[s][cls[i]]=ok[s][ng[cls[i]]]=1;}
 vector<int> f[2];vector<G> g[2];int full=(1<<q)-1;double exv[2][16]={};
 for(int s=0;s<2;s++){f[s].assign(1<<q,-1);g[s].resize(1<<q);for(int m=full;m>=0;m--)if(f[s][m]<0&&__builtin_popcount(m)>=q-5){G b=inner(m,ok[s],60000);
   for(int t=0;t<q;t++){int mm=0;for(int r=0;r<q;r++)if(m>>r&1)mm|=1<<ad[r][t];if(f[s][mm]>=0)continue;f[s][mm]=b.size();for(auto&x:b)g[s][mm].push_back({ad[x.first][t],ad[x.second][t]});}
   int k=__builtin_popcount(m);exv[s][k]=max(exv[s][k],(double)b.size());}
  if(!nn){printf("side%d:",s);for(int k=q;k>=q-5;k--)printf(" %d:%g",k,exv[s][k]);puts("");}}
 if(!nn)return 0;
 M=(A+B)*q;n=M;A_=A;B_=B;pn.assign(M,{});{ifstream h(string("biaf_")+v[1]+".txt");int a,l;while(h>>a>>l)if(a<A*q&&l-q*q<B*q){l=l-q*q+A*q;pn[a].push_back(l);pn[l].push_back(a);}}
 int full3[2]={(int)exv[0][q],(int)exv[1][q]};
 vector<int> mk(A+B,full),dg(M,0);auto kp=[&](int u){return mk[u/q]>>(u%q)&1;};
 auto F=[&](int b,int m)->double{int s=b>=A;int x=f[s][m];if(x<0)return -50;double lim=min<double>(bonus,max(0.,(double)max(exv[0][__builtin_popcount(m)],exv[1][__builtin_popcount(m)])-x));return x+lim;};
 for(int i=0;i<M-nn;i++){int b=i%(A+B),r;do r=rnd()%q;while(!(mk[b]>>r&1));mk[b]^=1<<r;}
 double S=0;for(int u=0;u<M;u++)for(int w:pn[u])dg[u]+=kp(w);for(int u=0;u<A*q;u++)if(kp(u))S+=dg[u];for(int b=0;b<A+B;b++)S+=F(b,mk[b]);
 double bS=0;vector<int> bk=mk;for(long t=0;t<IT;t++){double Tm=1.2*pow(.08,(double)t/IT);int u,w;do{u=rnd()%M;w=rnd()%4?u/q*q+rnd()%q:rnd()%M;}while(!kp(u)||kp(w));
  int a=u/q,b=w/q;double de;if(a==b)de=F(a,mk[a]^(1<<u%q)^(1<<w%q))-F(a,mk[a]);else de=F(a,mk[a]^(1<<u%q))-F(a,mk[a])+F(b,mk[b]^(1<<w%q))-F(b,mk[b]);int adj=0;for(int z:pn[u])adj|=z==w;de+=dg[w]-adj-dg[u];
  if(de>=0||exp(de/Tm)>(rnd()>>11)*0x1p-53){mk[a]^=1<<u%q;mk[b]^=1<<w%q;for(int z:pn[u])dg[z]--;for(int z:pn[w])dg[z]++;S+=de;if(S>bS+1e-9){bS=S;bk=mk;}}}
 mk=bk;double secs=atof(v[10]);double temp=atof(v[11]);long it2=atol(v[12]);string od=v[13];
 // args 8,9 are A B
 auto kv=[&](){vector<char> k(M);for(int u=0;u<M;u++)k[u]=kp(u);return k;};fill(dg.begin(),dg.end(),0);for(int u=0;u<M;u++)for(int w:pn[u])dg[u]+=kp(w);
 auto blk=[&](int b){vector<int> r;for(auto&x:g[b>=A][mk[b]])r.push_back(::id(b*q+x.first,b*q+x.second));return r;};
 vector<int> in;for(int b=0;b<A+B;b++)for(int x:blk(b))in.push_back(x);
 int cur;in=solve(kv(),in,300000,cur);int first=cur,best=0;string old;long mvs=0,acc=0;
 auto save=[&](){if(old.size())remove(old.c_str());best=cur;old=od+"/"+to_string(nn)+"_"+to_string(best)+"_J"+to_string(seed)+".txt";ofstream fo(old);vector<int> id2(M,-1);int j=0;for(int u=0;u<M;u++)if(kp(u))id2[u]=j++;for(int u=0;u<A*q;u++)if(kp(u))for(int w:pn[u])if(kp(w))fo<<id2[u]<<" "<<id2[w]<<"\n";for(int x:in)fo<<id2[x/N]<<" "<<id2[x%N]<<"\n";};save();
 auto t0=chrono::steady_clock::now();
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){
  auto omk=mk;auto odg=dg;double tot=0;int r=1+rnd()%2;set<int> tb;
  for(int i=0;i<r;i++){int u,w;do{u=rnd()%M;w=rnd()%3?u/q*q+rnd()%q:rnd()%M;}while(!kp(u)||kp(w));int a=u/q,b=w/q;double de;
   if(a==b)de=F(a,mk[a]^(1<<u%q)^(1<<w%q))-F(a,mk[a]);else de=F(a,mk[a]^(1<<u%q))-F(a,mk[a])+F(b,mk[b]^(1<<w%q))-F(b,mk[b]);int adj=0;for(int z:pn[u])adj|=z==w;de+=dg[w]-adj-dg[u];tot+=de;tb.insert(a);tb.insert(b);
   mk[a]^=1<<u%q;mk[b]^=1<<w%q;for(int z:pn[u])dg[z]--;for(int z:pn[w])dg[z]++;}
  if(tot<-1.2){mk=omk;dg=odg;continue;}
  vector<int> in2;for(int b:tb)for(int x:blk(b))in2.push_back(x);for(int x:in)if(!tb.count(x/N/q)||!tb.count(x%N/q)||x/N/q!=x%N/q)in2.push_back(x);
  int e;auto gg=solve(kv(),in2,it2,e);mvs++;
  if(e>=cur||exp((e-cur)/temp)>(rnd()>>11)*0x1p-53){cur=e;in=gg;acc++;if(cur>best)save();}else{mk=omk;dg=odg;}}
 printf("%d proxy %.1f first %d best %d cur %d moves %ld acc %ld s%llu\n",nn,bS,first,best,cur,mvs,acc,seed);}
