// SA over edge orbits of a cyclic/metacyclic group acting on n vertices; maximize edges with girth>=5
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
static u64 s0,s1; static inline u64 rnd(){u64 a=s0,b=s1;s0=b;a^=a<<23;s1=a^b^(a>>17)^(b>>26);return s1+b;}
static inline double ur(){return (rnd()>>11)*0x1p-53;}
const int N=256; struct B{u64 w[4];};
int n; B A[N]; vector<int> nb[N]; int oid[N][N];
struct O{vector<pair<int,int>> e;bool in=false;}; vector<O> orb;
inline bool adj(int a,int b){return A[a].w[b>>6]>>(b&63)&1;}
void addE(int a,int b){A[a].w[b>>6]|=1ull<<(b&63);A[b].w[a>>6]|=1ull<<(a&63);nb[a].push_back(b);nb[b].push_back(a);}
void rm1(vector<int>&v,int x){for(auto&y:v)if(y==x){y=v.back();v.pop_back();return;}}
void delE(int a,int b){A[a].w[b>>6]&=~(1ull<<(b&63));A[b].w[a>>6]&=~(1ull<<(a&63));rm1(nb[a],b);rm1(nb[b],a);}
int E=0; void ins(int o){for(auto&p:orb[o].e)addE(p.first,p.second);orb[o].in=true;E+=orb[o].e.size();}
void del(int o){for(auto&p:orb[o].e)delE(p.first,p.second);orb[o].in=false;E-=orb[o].e.size();}
inline int cnt(const B&x,const B&y){return __builtin_popcountll(x.w[0]&y.w[0])+__builtin_popcountll(x.w[1]&y.w[1])+__builtin_popcountll(x.w[2]&y.w[2])+__builtin_popcountll(x.w[3]&y.w[3]);}
int paths(int u,int v){int c=cnt(A[u],A[v]);for(int a:nb[u])c+=cnt(A[a],A[v]);return c;}
// find cycle of len 3/4 through edge uv; returns random removable orbit, -1 none, -2 stuck
int conflict(int u,int v,int o){int cand[3],c=0;
 for(int a:nb[u])if(a!=v){ if(adj(a,v)){int x=oid[u][a],y=oid[a][v];if(x!=o)cand[c++]=x;if(y!=o)cand[c++]=y;return c?cand[rnd()%c]:-2;}
  for(int i=0;i<4;i++){u64 z=A[a].w[i]&A[v].w[i];if(i==(u>>6))z&=~(1ull<<(u&63));if(z){int b=i*64+__builtin_ctzll(z);int x=oid[u][a],y=oid[a][b],w=oid[b][v];if(x!=o)cand[c++]=x;if(y!=o)cand[c++]=y;if(w!=o)cand[c++]=w;return c?cand[rnd()%c]:-2;}}}
 return -1;}
int main(int c,char**v){ // n m r q seed secs T0 T1 out ; group x->r x+1 : Z_m semidirect <r>, f=n%m fixed unless f given
 n=atoi(v[1]);int m=atoi(v[2]),r=atoi(v[3]),f=atoi(v[4]);u64 seed=atoll(v[5]);double secs=atof(v[6]),T0=atof(v[7]),T1=atof(v[8]);string out=v[9];
 s0=seed*0x9E3779B97F4A7C15ull+1;s1=seed^0xD1B54A32D192ED03ull;for(int i=0;i<20;i++)rnd();
vector<vector<int>> gen; if(v[2][0]=='P'){ifstream g(v[3]);int k;g>>k;while(k--){vector<int>p(n);for(auto&x:p)g>>x;gen.push_back(p);}m=1;r=1;}else{ bool fld=v[2][strlen(v[2])-1]=='E'; vector<vector<int>> adds; vector<int> mulg;
 if(fld){ // field GF(p^a): r = order of multiplier
  int p=m%2==0?2:m%3==0?3:m%5==0?5:7,a=0,t=m;while(t>1)t/=p,a++;
  map<int,vector<int>> pol={{4,{1,1}},{8,{1,1,0}},{16,{1,1,0,0}},{32,{1,0,1,0,0}},{9,{1,2}},{27,{2,1,0}},{25,{3,1}},{49,{4,1}}}; // x^a = -(coeffs): stored as low coeffs of x^a reduction
  pol[2]={1};pol[3]={2};pol[5]={2};pol[7]={3};if(m==9)pol[9]={1,1}; if(m==27)pol[27]={2,1,0}; if(m==25)pol[25]={3,4}; if(m==49)pol[49]={4,1};
  auto dg=[&](int x){vector<int>q(a);for(int i=0;i<a;i++)q[i]=x%p,x/=p;return q;};auto un=[&](vector<int>q){int x=0;for(int i=a-1;i>=0;i--)x=x*p+q[i];return x;};
  auto mx=[&](int x){auto q=dg(x);int h=q[a-1];for(int i=a-1;i>0;i--)q[i]=q[i-1];q[0]=0;for(int i=0;i<a;i++)q[i]=(q[i]+h*pol[m][i])%p;return un(q);};
  for(int i=0;i<a;i++){vector<int>w(m);int pw=1;for(int j=0;j<i;j++)pw*=p;for(int x=0;x<m;x++){auto q=dg(x);q[i]=(q[i]+1)%p;w[x]=un(q);}adds.push_back(w);}
  int od=1,y=mx(1);while(y!=1){y=mx(y);od++;if(od>m)break;} if(od!=m-1)fprintf(stderr,"warn: not primitive %d ord %d\n",m,od);
  mulg.resize(m);for(int x=0;x<m;x++){int z=x;for(int i=0;i<od/max(r,1);i++)z=mx(z);mulg[x]=z;}
 }else{vector<int>w(m);for(int x=0;x<m;x++)w[x]=(x+1)%m;adds.push_back(w);mulg.resize(m);for(int x=0;x<m;x++)mulg[x]=x*r%m;}
 int k=(n-f)/m; assert(k*m+f==n);
  {vector<int>p(n);for(auto&w:adds){for(int i=0;i<n;i++)p[i]=i<f?i:f+(i-f)/m*m+w[(i-f)%m];gen.push_back(p);}
  if(r>1){ // multiplier fixes each orbit, or permutes orbits in cycles of length ord(r) at random
   int od=1,t=mulg[1];while(t!=1){t=mulg[t];od++;} vector<int> perm(k);iota(perm.begin(),perm.end(),0);
   int cyc=rnd()%(k/od+1);for(int i=0;i<cyc;i++)for(int j=0;j<od;j++)perm[i*od+j]=i*od+(j+1)%od;
   int fc=f/od?rnd()%(f/od+1):0;for(int i=0;i<n;i++){if(i<f)p[i]=i<fc*od?i/od*od+(i%od+1)%od:i;else p[i]=f+perm[(i-f)/m]*m+mulg[(i-f)%m];}gen.push_back(p);}}
}
 memset(oid,-1,sizeof oid);
 for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(oid[a][b]<0){O o;int id=orb.size();vector<pair<int,int>>q{{a,b}};oid[a][b]=oid[b][a]=id;for(size_t i=0;i<q.size();i++)for(auto&g:gen){int x=g[q[i].first],y=g[q[i].second];if(oid[x][y]<0){oid[x][y]=oid[y][x]=id;q.push_back({x,y});}}o.e=q;orb.push_back(o);}
 vector<int> ok;for(size_t i=0;i<orb.size();i++){ins(i);if(conflict(orb[i].e[0].first,orb[i].e[0].second,i)==-1)ok.push_back(i);del(i);}
 if(c>10){ifstream fi(v[10]);int a,b;while(fi>>a>>b){int o=oid[a][b];if(!orb[o].in){ins(o);if(conflict(orb[o].e[0].first,orb[o].e[0].second,o)!=-1)del(o);}}fprintf(stderr,"seeded %d\n",E);}
 if(c>12){vector<int> o2;for(int o:ok)if(!orb[o].in){ins(o);if(conflict(orb[o].e[0].first,orb[o].e[0].second,o)==-1)o2.push_back(o);del(o);}ok=o2;fprintf(stderr,"free orbits %zu\n",ok.size());if(ok.empty())ok.push_back(0);}
 auto t0=chrono::steady_clock::now();double el=0;int best=0;vector<pair<int,int>> bg;vector<int> rem;double T=T0;
 double scale=0;for(int o:ok)scale+=orb[o].e.size();scale/=max<size_t>(1,ok.size());
 for(u64 it=0;;it++){ if(!(it&4095)){el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();if(el>secs)break;T=T0*pow(T1/T0,el/secs)*scale;}
  int o=ok[rnd()%ok.size()];if(orb[o].in)continue;int a=orb[o].e[0].first,b=orb[o].e[0].second;
  int p=paths(a,b);int w=orb[o].e.size(); double lim=w-T*log(ur()+1e-300); if(p>6)continue; 
  ins(o);rem.clear();int cost=0;bool bad=false;int x;while((x=conflict(a,b,o))!=-1){if(x==-2){bad=true;break;}cost+=orb[x].e.size();if(cost>lim){bad=true;break;}del(x);rem.push_back(x);}
  if(bad){del(o);for(int y:rem)ins(y);continue;}
  if(E>best){best=E;bg.clear();for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(adj(i,j))bg.push_back({i,j});}
 }
 printf("%d %d m=%s r=%d f=%d seed=%llu\n",n,best,v[2],r,f,seed);
 ofstream fo(out+"/"+to_string(n)+"_"+to_string(best)+"_m"+v[2]+"r"+to_string(r)+"f"+to_string(f)+(c>11?string("-")+v[11]:string())+"s"+to_string(seed)+".txt");for(auto&e:bg)fo<<e.first<<" "<<e.second<<"\n";
}
