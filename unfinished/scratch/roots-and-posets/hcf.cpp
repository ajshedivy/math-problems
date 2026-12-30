// test Reading Conj 7.3: cd-index of [u,v] <= cd-index of dual stacked d-polytope with d+1+l(u) facets
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned long long ull; 
const ll P=2305843009213693951LL; // 2^61-1 ; used for m in {2,3,4,6,inf}; for 5 use asym cartan with golden ratio mod P (5 is QR? checked)
ll mulm(ll a,ll b){return (__int128)a*b%P;} ll pw(ll a,ll e){ll r=1;while(e){if(e&1)r=mulm(r,a);a=mulm(a,a);e>>=1;}return r;}
int n,Lmax;size_t cap; int mm[8][8]; ll A[8][8]; typedef vector<ll> V;
void act(V&c,int i){ll ci=c[i];for(int j=0;j<n;j++)c[j]=((c[j]-mulm(A[i][j],ci))%P+P)%P;}
struct H{size_t operator()(const V&v)const{size_t h=0;for(ll x:v)h=h*1000003ull^x;return h;}};
int D; vector<vector<ll>> inv_; vector<vector<string>> mon; vector<vector<vector<ll>>> INV; vector<vector<vector<ll>>> bnd; // INV[d]: monomials x 2^d
void words(int d,string cur,vector<string>&o){if(d==0){o.push_back(cur);return;}words(d-1,cur+"c",o);if(d>=2)words(d-2,cur+"d",o);}
vector<ll> expandw(const string&w,int d){vector<ll> r(1,1);int len=0; // index bit i = letter i is b
 for(char ch:w){if(ch=='c'){vector<ll> q(1<<(len+1));for(int i=0;i<1<<len;i++){q[i]+=r[i];q[i|1<<len]+=r[i];}r=q;len++;}else{vector<ll> q(1<<(len+2));for(int i=0;i<1<<len;i++){q[i|1<<len]+=r[i];q[i|2<<len]+=r[i];}r=q;len+=2;}}return r;}
void prep(int d){vector<string> o;words(d,"",o);mon.push_back(o);int k=o.size(),N=1<<d;vector<vector<ll>> M(N,vector<ll>(k+N));for(int j=0;j<k;j++){auto e=expandw(o[j],d);for(int i=0;i<N;i++)M[i][j]=e[i];}for(int i=0;i<N;i++)M[i][k+i]=1;
 for(int j=0;j<k;j++){int p=j;while(p<N&&!M[p][j])p++;if(p>=N){puts("sing");exit(1);}swap(M[p],M[j]);ll iv=pw(M[j][j],P-2);for(auto&x:M[j])x=mulm(x,iv);for(int i=0;i<N;i++)if(i!=j&&M[i][j]){ll f=M[i][j];for(int c=0;c<k+N;c++)M[i][c]=((M[i][c]-mulm(f,M[j][c]))%P+P)%P;}}
 vector<vector<ll>> r(k,vector<ll>(N));for(int j=0;j<k;j++)for(int i=0;i<N;i++){ll x=M[j][k+i];if(x>P/2)x-=P;r[j][i]=x;}INV.push_back(r);} 
vector<ll> cdof(vector<ll> f,int d){for(int b=0;b<d;b++)for(int i=0;i<1<<d;i++)if(i>>b&1)f[i]-=f[i^1<<b];int k=mon[d].size();vector<ll> r(k);for(int j=0;j<k;j++){__int128 s=0;for(int i=0;i<1<<d;i++)s+=(__int128)INV[d][j][i]*f[i];ll x=(ll)(s%P);if(x>P/2)x-=P;if(x<-P/2)x+=P;r[j]=x;}return r;}
// flag f of dual stacked: dual of stacked. compute flag f for simplex, shaved simplex explicitly via truncation face lattice, then linear.
vector<ll> flagf(vector<vector<int>> lev,vector<vector<char>> le,int d){return {};}
vector<ll> polyflag(const vector<ull>&facetsOfVerts,int d,int nv){ // facets as vertex masks; build faces by intersections; rank by chain
 set<ull> F(facetsOfVerts.begin(),facetsOfVerts.end());bool ch=true;while(ch){ch=false;vector<ull> a(F.begin(),F.end());for(ull x:a)for(ull y:facetsOfVerts)if(F.insert(x&y).second)ch=true;}
 F.erase(0);vector<ull> a(F.begin(),F.end());sort(a.begin(),a.end(),[](ull x,ull y){return __builtin_popcountll(x)<__builtin_popcountll(y);});map<ull,int> rk;for(ull x:a){int r=0;for(auto&q:rk)if((q.first&x)==q.first)r=max(r,q.second);rk[x]=r+1;}
 vector<ll> f(1<<d);for(int S=0;S<1<<d;S++){map<ull,ll> cur;cur[0]=1;for(int i=0;i<d;i++)if(S>>i&1){map<ull,ll> nx;for(auto&q:rk)if(q.second==i+1)for(auto&c:cur)if((c.first&q.first)==c.first)nx[q.first]+=c.second;cur=nx;}ll s=0;for(auto&c:cur)s+=c.second;f[S]=s;}return f;}

vector<vector<ll>> sim,shv; int DM=4;
void setA(){for(int i=0;i<n;i++)for(int j=0;j<n;j++){if(i==j){A[i][j]=2;continue;}int m=mm[i][j];ll x;if(m==2)x=0;else if(m==3)x=P-1;else if(m==4)x=i<j?P-1:P-2;else if(m==6)x=i<j?P-1:P-3;else if(m==0)x=P-2;else {static map<int,ll> ZZ;if(!ZZ.count(m)){for(ll g=2;;g++){ll z=pw(g,(P-1)/(2*m));bool ok=pw(z,m)==P-1;for(int e=1;e<m&&ok;e++)if(m%e==0&&(pw(z,2*e)==1))ok=false;if(ok){ZZ[m]=z;break;}}}ll z=ZZ[m];x=P-(z+pw(z,P-2))%P;}A[i][j]=x;}}
struct Res{int score;int d,k,j;vector<int> u;ll val,B;};
// ideal of word; returns best (cd-B) over intervals with k>=1 & nontrivial, -1 if word not reduced
bool eval(const vector<int>&w0,Res&best,V&rho){ 
 vector<vector<int>> word;vector<int> len;unordered_map<V,int,H> id;auto ev=[&](const vector<int>&w){V y=rho;for(int t:w)act(y,t);return y;};
 int L=w0.size();vector<vector<int>> dn;
 // BFS downward: need reducedness: check w0 length via descent reduction: use subword sets sizes: compute ball lengths by building from prefix
 // length function via root positivity is awkward mod P; instead compute ideal bottom-up: D(ws)=D(w) u D(w)s with lengths
 word.push_back({});len.push_back(0);id[rho]=0; vector<int> cur={0};int top=0;
 for(int t:w0){V y=ev(word[top]);act(y,t);if(id.count(y)&&len[id[y]]<len[top])return false; vector<int> old=cur;
   for(int e:old){V z=ev(word[e]);act(z,t);if(!id.count(z)){id[z]=word.size();auto w=word[e];w.push_back(t);word.push_back(w);len.push_back(len[e]+1);cur.push_back(id[z]);}}
   top=id[y];}
 int N=word.size();if(len[top]!=L)return false;
 dn.assign(N,{});for(int x=0;x<N;x++){set<int> s;auto&w=word[x];for(size_t k=0;k<w.size();k++){V y=rho;for(size_t t=0;t<w.size();t++)if(t!=k)act(y,w[t]);auto it=id.find(y);if(it==id.end()){puts("miss");exit(1);}if(len[it->second]==len[x]-1)s.insert(it->second);}dn[x].assign(s.begin(),s.end());}
 vector<vector<int>> lv(1,{top});for(int r=1;r<=L;r++){set<int> s;for(int y:lv.back())for(int z:dn[y])s.insert(z);lv.push_back(vector<int>(s.begin(),s.end()));}
 vector<vector<ll>> F(N);vector<vector<vector<int>>> up(N);up[top]={{top}};best.score=-1000000;
 for(int r=1;r<=L&&r<=D+1;r++){vector<vector<int>> par(N);for(int y:lv[r-1])for(int z:dn[y])par[z].push_back(y);
  for(int u:lv[r]){auto&U=up[u];U.resize(r+1);U[0]={u};U[1]=par[u];for(int j=2;j<=r;j++){vector<char> mk(N);for(int y:par[u])for(int z:up[y][j-1])if(!mk[z]){mk[z]=1;U[j].push_back(z);}}
   int d=r-1;auto&f=F[u];f.assign(1<<d,0);f[0]=1;for(int S=1;S<1<<d;S++){int s=__builtin_ctz(S);ll t=0;for(int y:U[s+1])t+=F[y][S>>(s+1)];f[S]=t;}
   if(d>=DM&&len[u]>=2){auto cd=cdof(f,d);int k=len[u];for(size_t j=0;j<cd.size();j++){ll B=sim[d][j]+k*(shv[d][j]-sim[d][j]);int sc=cd[j]-B; if(sc==0&&(j==0||j==1||k==0))continue; if(sc>best.score)best={sc,d,k,(int)j,word[u],cd[j],B};}}
  }}
 return true;}
int main(int c,char**v){double secs=atof(v[1]);int L0=atoi(v[2]);D=atoi(v[3]);int nn=atoi(v[4]);DM=atoi(v[6]);mt19937_64 R(atoi(v[5]));for(int d=0;d<=D;d++)prep(d);sim.resize(D+1);shv.resize(D+1);
 for(int d=1;d<=D;d++){vector<ull> F;ull all=(1ull<<(d+1))-1;for(int i=0;i<=d;i++)F.push_back(all^1ull<<i);if(d==1){sim[d]=cdof({1,2},1);shv[d]=sim[d];continue;}sim[d]=cdof(polyflag(F,d,d+1),d);
  vector<ull> G;for(int i=0;i<=d;i++){ull m=0;for(int j=1;j<=d;j++)if(j!=i){m|=1ull<<j;if(i!=0)m|=1ull<<(d+j);}G.push_back(m);}ull m=0;for(int j=1;j<=d;j++)m|=1ull<<(d+j);G.push_back(m);shv[d]=cdof(polyflag(G,d,2*d+1),d);}
 int ms[]={2,3,4,6,0,5,7};auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};map<pair<int,int>,ll> hist;ll it=0;
 while(el()<secs){n=nn;{string ty=v[7];for(int i=0;i<n;i++)for(int j=0;j<n;j++)mm[i][j]=2;auto E=[&](int i,int j,int m){mm[i][j]=mm[j][i]=m;};if(ty=="A"||ty=="B"||ty=="H"||ty=="F")for(int i=0;i+1<n;i++)E(i,i+1,ty=="B"&&i==0?4:ty=="H"&&i==0?5:ty=="F"&&i==1?4:3);if(ty=="D"){for(int i=0;i+2<n;i++)E(i,i+1,3);E(n-3,n-1,3);}if(ty=="E"){for(int i=0;i+2<n;i++)E(i,i+1,3);E(2,n-1,3);}if(ty=="At"){for(int i=0;i<n;i++)E(i,(i+1)%n,3);}if(ty=="Dt"){for(int i=1;i<n;i++)E(0,i,3);}}setA();V rho(n);for(auto&x:rho)x=R()%P;vector<int> w;Res r;{auto lt=[&](const vector<int>&q){V y=rho;for(int t:q)act(y,t);return y;};int guard=0;while((int)w.size()<L0&&guard<2000){guard++;w.push_back(R()%n);if(!eval(w,r,rho))w.pop_back();}if((int)w.size()<L0)continue;}
  int st=0;while(st<150&&el()<secs){it++;auto w2=w;int sm[8][8];memcpy(sm,mm,sizeof mm);int k=1+R()%3;if(k==0){int i=R()%n,j=R()%n;if(i==j)continue;mm[i][j]=mm[j][i]=ms[R()%7];setA();}else if(k==1)w2[R()%L0]=R()%n;else if(k==2)swap(w2[R()%L0],w2[R()%L0]);else{int p=R()%L0;w2.erase(w2.begin()+p);w2.insert(w2.begin()+R()%L0,R()%n);}
   Res q;if(eval(w2,q,rho)&&q.score>=r.score){if(q.score>r.score)st=0;else st++;w=w2;r=q;}else{memcpy(mm,sm,sizeof mm);setA();st++;}
   if(r.score>0){printf("COUNTER d=%d k=%d %s: %lld > %lld n=%d m:",r.d,r.k,mon[r.d][r.j].c_str(),r.val,r.B,n);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)printf(" %d",mm[i][j]);printf(" v=");for(int x:w)printf("%d",x);printf(" u=");for(int x:r.u)printf("%d",x);puts("");return 0;}}
  hist[{r.score,r.d*100+r.k}]++;}
 printf("L=%d n=%d it=%lld\n",L0,nn,it);int z=0;for(auto a=hist.rbegin();a!=hist.rend()&&z<6;++a,z++)printf(" score %d d,k=%d x%lld\n",a->first.first,a->first.second,a->second);}
