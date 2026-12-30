// structured start: biaffine plane of order q minus deleted points/lines, chosen so that incidences + best class-restricted inner graphs is largest.
// des q n seed iters outprefix Dmask(point-side difference classes as bitmask) bonus [A B] [table only: n=0]
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u64;
static u64 s0,s1;static inline u64 rnd(){u64 a=s0,b=s1;s0=b;a^=a<<23;s1=a^b^(a>>17)^(b>>26);return s1+b;}
int q;vector<vector<int>> ad;vector<int> ng;
typedef vector<pair<int,int>> G;
G inner(int mask,const int*C,int iters){vector<pair<int,int>> P;for(int d=1;d<=q/2;d++)for(int u=0;u<q;u++)if(C[d]>>u&1){int b=(u+d)%q;if(mask>>u&1&&mask>>b&1)P.push_back({min(u,b),max(u,b)});}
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
 // config: W1,V1 W2,V2 ... from file named by argument 6
 int C[2][16]={};{ifstream h(v[6]);char ch;for(int i=1;i<=q/2;i++)h>>C[0][i]>>ch>>C[1][i];}
 vector<int> f[2];vector<G> g[2];int full=(1<<q)-1;double exv[2][16]={};int mind=c>10?atoi(v[10]):5;
 string tf=string(v[6])+".tab";for(int s=0;s<2;s++){f[s].assign(1<<q,-1);g[s].resize(1<<q);}
 {ifstream t(tf);int s,m,k;if(t){while(t>>s>>m>>k){f[s][m]=k;g[s][m].resize(k);for(auto&x:g[s][m])t>>x.first>>x.second;}}
  else{ofstream o(tf+to_string(seed));for(int s=0;s<2;s++)for(int m=full;m>=0;m--)if(__builtin_popcount(m)>=q-mind){auto G1=inner(m,C[s],12000);f[s][m]=G1.size();g[s][m]=G1;o<<s<<" "<<m<<" "<<G1.size();for(auto&x:G1)o<<" "<<x.first<<" "<<x.second;o<<"\n";}o.close();rename((tf+to_string(seed)).c_str(),tf.c_str());}}
 for(int s=0;s<2;s++)for(int m=0;m<=full;m++)if(f[s][m]>=0){int k=__builtin_popcount(m);exv[s][k]=max(exv[s][k],(double)f[s][m]);}
 if(!nn)return 0;
 int M=(A+B)*q;vector<vector<int>> pn(M);{ifstream h(string("biaf_")+v[1]+".txt");int a,l;int i4=1;while(i4*4%q!=1)i4++;while(h>>a>>l)if(a<A*q&&l-q*q<B*q){int x=a/q,m=(l-q*q)/q;a=x*q+((a%q-x*x)%q+q)%q;l=A*q+m*q+((l%q-q*q%q+m*m*i4)%q+q)%q;pn[a].push_back(l);pn[l].push_back(a);}}
 int full3[2]={(int)exv[0][q],(int)exv[1][q]};
 vector<int> mk(A+B,full),dg(M,0);auto kp=[&](int u){return mk[u/q]>>(u%q)&1;};
 auto F=[&](int b,int m)->double{int s=b>=A;int x=f[s][m];if(x<0)return -50;double lim=min<double>(bonus,max(0.,(double)max(exv[0][__builtin_popcount(m)],exv[1][__builtin_popcount(m)])-x));return x+lim;};
 for(int i=0;i<M-nn;i++){int b=i%(A+B),r;do r=rnd()%q;while(!(mk[b]>>r&1));mk[b]^=1<<r;}
 double S=0;for(int u=0;u<M;u++)for(int w:pn[u])dg[u]+=kp(w);for(int u=0;u<A*q;u++)if(kp(u))S+=dg[u];for(int b=0;b<A+B;b++)S+=F(b,mk[b]);
 double bS=0;vector<int> bk=mk;for(long t=0;t<IT;t++){double Tm=1.2*pow(.08,(double)t/IT);int u,w;do{u=rnd()%M;w=rnd()%4?u/q*q+rnd()%q:rnd()%M;}while(!kp(u)||kp(w));
  int a=u/q,b=w/q;double de;if(a==b)de=F(a,mk[a]^(1<<u%q)^(1<<w%q))-F(a,mk[a]);else de=F(a,mk[a]^(1<<u%q))-F(a,mk[a])+F(b,mk[b]^(1<<w%q))-F(b,mk[b]);int adj=0;for(int z:pn[u])adj|=z==w;de+=dg[w]-adj-dg[u];
  if(de>=0||exp(de/Tm)>(rnd()>>11)*0x1p-53){mk[a]^=1<<u%q;mk[b]^=1<<w%q;for(int z:pn[u])dg[z]--;for(int z:pn[w])dg[z]++;S+=de;if(S>bS+1e-9){bS=S;bk=mk;}}}
 mk=bk;vector<int> id(M,-1);int j=0;for(int u=0;u<M;u++)if(kp(u))id[u]=j++;int cr=0,in=0;ofstream o1(out),o2(out+".in"),o3(out+".k");
 for(int u=0;u<M;u++)if(kp(u))o3<<u<<"\n";for(int u=0;u<A*q;u++)if(kp(u))for(int w:pn[u])if(kp(w))o1<<id[u]<<" "<<id[w]<<"\n",cr++;
 for(int b=0;b<A+B;b++)for(auto&x:g[b>=A][mk[b]])o2<<id[b*q+x.first]<<" "<<id[b*q+x.second]<<"\n",in++;
 printf("n %d cross %d inner %d total %d proxy %.1f sizes",nn,cr,in,cr+in,bS);for(int b=0;b<A+B;b++)printf(" %d%s",__builtin_popcount(mk[b]),b==A-1?" |":"");puts("");}
