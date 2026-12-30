// structured start: biaffine plane of order q minus deleted points/lines, chosen so that incidences + best class-restricted inner graphs is largest.
// des q n seed iters outprefix Dmask(point-side difference classes as bitmask) bonus [A B] [table only: n=0]
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u64;
static u64 s0,s1;static inline u64 rnd(){u64 a=s0,b=s1;s0=b;a^=a<<23;s1=a^b^(a>>17)^(b>>26);return s1+b;}
int q;vector<vector<int>> ad;vector<int> ng;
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
 for(int s=0;s<2;s++){f[s].assign(1<<q,-1);g[s].resize(1<<q);for(int m=full;m>=0;m--)if(f[s][m]<0&&__builtin_popcount(m)>=(q<=9?0:q-5)){G b=inner(m,ok[s],60000);
   for(int t=0;t<q;t++){int mm=0;for(int r=0;r<q;r++)if(m>>r&1)mm|=1<<ad[r][t];if(f[s][mm]>=0)continue;f[s][mm]=b.size();for(auto&x:b)g[s][mm].push_back({ad[x.first][t],ad[x.second][t]});}
   int k=__builtin_popcount(m);exv[s][k]=max(exv[s][k],(double)b.size());}
  if(!nn){printf("side%d:",s);for(int k=q;k>=q-5;k--)printf(" %d:%g",k,exv[s][k]);puts("");}}
 if(!nn)return 0;
 int M=(A+B)*q;vector<vector<int>> pn(M);{ifstream h(string("biaf_")+v[1]+".txt");int a,l;while(h>>a>>l)if(a<A*q&&l-q*q<B*q){l=l-q*q+A*q;pn[a].push_back(l);pn[l].push_back(a);}}
 int full3[2]={(int)exv[0][q],(int)exv[1][q]};
 vector<int> mk(A+B,full),dg(M,0);auto kp=[&](int u){return mk[u/q]>>(u%q)&1;};
 auto F=[&](int b,int m)->double{int s=b>=A;int x=f[s][m];if(x<0)return -50;double lim=min<double>(bonus,max(0.,(double)max(exv[0][__builtin_popcount(m)],exv[1][__builtin_popcount(m)])-x));return x+lim;};
 const char*ST=getenv("START");long NM=getenv("NM")?atol(getenv("NM")):0;if(ST){fill(mk.begin(),mk.end(),0);ifstream h(ST);int u;while(h>>u)mk[u/q]|=1<<(u%q);}
 else for(int i=0;i<M-nn;i++){int b=i%(A+B),r;do r=rnd()%q;while(!(mk[b]>>r&1));mk[b]^=1<<r;}
 int MG=getenv("MG")?atoi(getenv("MG")):0;int K=atoi(v[10]);double lam=c>11?atof(v[11]):1;
 for(int u=0;u<M;u++)for(int w:pn[u])dg[u]+=kp(w);
 auto V=[&](int u)->double{if(!kp(u))return 0;int t=K-dg[u];return lam*((t>3?(t-3)*1.0:0)+(t<1?(1-t)*.7:0));};
 vector<double> nd(A+B,0);auto FB=[&](int b){int s=b>=A;int x=f[s][mk[b]];if(x<0)return 1e4;int need=0;for(int r=0;r<q;r++)if(mk[b]>>r&1)need+=K-dg[b*q+r];return max(0,need+MG-2*x)+0.;};
 vector<double> cb(A+B);double S=0;for(int b=0;b<A+B;b++)S+=cb[b]=FB(b);for(int u=0;u<M;u++)S+=V(u);
 double bS=1e18;vector<int> bk=mk;for(long t=0;t<IT;t++){double Tm=ST?1.0:2.5*pow(.06,(double)t/IT);int u,w;do{u=rnd()%M;w=rnd()%4?u/q*q+rnd()%q:rnd()%M;}while(!kp(u)||kp(w));
  int a=u/q,b=w/q;vector<int> tb={a};if(b!=a)tb.push_back(b);vector<int> tv={u,w};for(int z:pn[u])tv.push_back(z);for(int z:pn[w])tv.push_back(z);
  // blocks of the neighbours all change need by one
  double o=0,nw=0;sort(tv.begin(),tv.end());tv.erase(unique(tv.begin(),tv.end()),tv.end());vector<char> ib(A+B,0);for(int z:tv)ib[z/q]=1;
  for(int x=0;x<A+B;x++)if(ib[x])o+=cb[x];for(int z:tv)o+=V(z);
  mk[a]^=1<<u%q;mk[b]^=1<<w%q;for(int z:pn[u])dg[z]--;for(int z:pn[w])dg[z]++;
  vector<double> nc(A+B);for(int x=0;x<A+B;x++)if(ib[x])nw+=nc[x]=FB(x);for(int z:tv)nw+=V(z);double de=nw-o;
  if(de<=0||exp(-de/Tm)>(rnd()>>11)*0x1p-53){S+=de;for(int x=0;x<A+B;x++)if(ib[x])cb[x]=nc[x];if(ST){bk=mk;bS=S;if(--NM<=0)break;}else if(S<bS-1e-9){bS=S;bk=mk;if(S<1e-9)break;}}
  else{for(int z:pn[u])dg[z]++;for(int z:pn[w])dg[z]--;mk[a]^=1<<u%q;mk[b]^=1<<w%q;}}
 mk=bk;vector<int> id(M,-1);int j=0;for(int u=0;u<M;u++)if(kp(u))id[u]=j++;int cr=0,in=0;ofstream o1(out),o2(out+".in"),o3(out+".k");
 for(int u=0;u<M;u++)if(kp(u))o3<<u<<"\n";for(int u=0;u<A*q;u++)if(kp(u))for(int w:pn[u])if(kp(w))o1<<id[u]<<" "<<id[w]<<"\n",cr++;
 for(int b=0;b<A+B;b++)for(auto&x:g[b>=A][mk[b]])o2<<id[b*q+x.first]<<" "<<id[b*q+x.second]<<"\n",in++;
 printf("n %d cross %d inner %d total %d proxy %.1f sizes",nn,cr,in,cr+in,bS);for(int b=0;b<A+B;b++)printf(" %d%s",__builtin_popcount(mk[b]),b==A-1?" |":"");puts("");}
