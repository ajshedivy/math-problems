// Independent check of Reading's bound for k=1. No braid moves and no lazy case splitting.
// An element is the image of a random vector under a reflection representation over F_p, p prime, p = 1 mod 1680
// (a_ij random, a_ij a_ji = 4cos^2(pi/m), or both random when m is "large"). Only equality of elements is used:
//  * every product of a subword of Q lies below v (if Q is reduced), so has a reduced word inside Q; hence
//    length(x) = least size of a subword with product x, and Q is reduced iff no proper subword has product v;
//  * lower covers of x: delete one letter from one reduced word of x.
// If m(a,b) > T, T = longest alternating subword of Q in a,b, no braid move for a,b occurs in any reduced word of
// any x <= v (subword property), so m runs over 2..T and "large". usage: r4_k1 d all part of [word]; all=1: also words with <=2 s or <=2 others
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef __uint128_t U; typedef long long ll;
u P; u mul(u a,u b){return (U)a*b%P;} u pw(u a,u e){u r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
u inv(u a){return pw(a,P-2);} u add(u a,u b){u c=a+b;return c>=P?c-P:c;} u sub(u a,u b){return a>=b?a-b:a+P-b;}
bool prime(u n){u o=P;P=n;bool ok=true;u s=n-1;int r=0;while(!(s&1))s>>=1,r++;
 for(u a:{2,3,5,7,11,13,17,19,23,29,31,37}){u x=pw(a,s);if(x==1||x==n-1)continue;bool c=true;for(int i=1;i<r;i++){x=mul(x,x);if(x==n-1){c=false;break;}}if(c){ok=false;break;}}P=o;return ok;}
mt19937_64 rng(20261230); u rnd(){return rng()%(P-2)+1;}
int d,L,n; u four[10]; // 4cos^2(pi/m)=2+z+1/z, z primitive m-th root of 1
typedef array<u,7> V; int Q[10]; u A[7][7];
vector<string> cw; vector<vector<pair<int,int>>> ex; map<string,ll> best,bnd;
void gen(int r,string s){if(!r){cw.push_back(s);return;} gen(r-1,s+"c"); if(r>1)gen(r-2,s+"d");}
// cd-coefficients by solving with greatest words: leading word d->ba, c->b (largest); eliminate from the top
vector<int> lead;
void setup(){gen(d,"");auto l=[](const string&s){string r;for(char c:s)r+=c=='c'?"b":"ba";return r;};
 sort(cw.begin(),cw.end(),[&](const string&a,const string&b){return l(a)>l(b);});
 for(auto&s:cw){map<string,int>m{{"",1}};for(char c:s){map<string,int>q;for(auto&e:m)for(string t:c=='c'?vector<string>{"a","b"}:vector<string>{"ab","ba"})q[e.first+t]+=e.second;m=q;}
  auto code=[](const string&t){int x=0;for(size_t i=0;i<t.size();i++)if(t[i]=='b')x|=1<<i;return x;};
  vector<pair<int,int>>v;for(auto&e:m)v.push_back({code(e.first),e.second});ex.push_back(v);lead.push_back(code(l(s)));}}
vector<ll> cd(const vector<ll>&f){vector<ll>h(1<<d);for(int S=0;S<1<<d;S++){for(int T=S;;T=(T-1)&S){h[S]+=(__builtin_popcount(S^T)&1?-f[T]:f[T]);if(!T)break;}}
 vector<ll>r;for(size_t j=0;j<cw.size();j++){ll c=h[lead[j]];r.push_back(c);for(auto&e:ex[j])h[e.first]-=c*e.second;}for(ll x:h)if(x){puts("NOT A CD POLYNOMIAL");exit(1);}return r;}
ll cases=0,red=0,viol=0,words=0;
struct Hs{size_t operator()(const V&v)const{return v[0]^(v[1]*0x9E3779B97F4A7C15ull);}};
void run(){cases++; int N=1<<L; static V val[1024]; V b{};for(int i=0;i<n;i++)b[i]=rnd(); val[0]=b;
 // val[S] = q_{i1} q_{i2} ... b, i1<i2<..: apply lowest position last
 for(int S=1;S<N;S++){int i=__builtin_ctz(S),q=Q[i];V x=val[S&(S-1)];u t=0;for(int j=0;j<n;j++)t=add(t,mul(A[q][j],x[j]));x[q]=sub(x[q],t);val[S]=x;}
 static vector<int> ord; if((int)ord.size()!=N){ord.resize(N);iota(ord.begin(),ord.end(),0);stable_sort(ord.begin(),ord.end(),[](int a,int b){return __builtin_popcount(a)<__builtin_popcount(b);});}
 unordered_map<V,int,Hs> id; id.reserve(2*N); static int el[1024]; vector<int> rep;
 for(int S:ord){auto r=id.emplace(val[S],rep.size());if(r.second)rep.push_back(S);el[S]=r.first->second;}
 if(rep[el[N-1]]!=N-1)return; // not reduced
 red++; int m=rep.size(); vector<vector<int>> lev(L+1); vector<bitset<1024>> dn(m); vector<char> in(m); int s=-1; vector<int> pos(m);
 for(int e=0;e<m;e++){int S=rep[e],l=__builtin_popcount(S); if(l==1&&Q[__builtin_ctz(S)]==0){s=e;in[e]=1;}
  for(int i=0;i<L;i++)if(S>>i&1){int y=el[S^(1<<i)];if(__builtin_popcount(rep[y])==l-1&&in[y]){in[e]=1;dn[e]|=dn[y];dn[e][y]=1;}} if(in[e])lev[l].push_back(e);}
 if(s<0){puts("no s");exit(1);} vector<ll> f(1<<d);f[0]=1; vector<vector<ll>> c(1<<d);
 for(int S=1;S<1<<d;S++){int t=31-__builtin_clz(S),R=S^(1<<t);auto&X=lev[t+2];c[S].resize(X.size());
  if(!R)for(auto&z:c[S])z=1;else{int q=31-__builtin_clz(R);auto&Y=lev[q+2];for(size_t i=0;i<X.size();i++)for(size_t j=0;j<Y.size();j++)if(dn[X[i]][Y[j]])c[S][i]+=c[R][j];}
  for(ll z:c[S])f[S]+=z;}
 auto r=cd(f);bool bad=false;for(size_t j=0;j<cw.size();j++){auto&B=best[cw[j]];B=max(B,r[j]);if(r[j]>bnd[cw[j]])bad=true;}
 if(bad&&viol++<3){printf("VIOLATION");for(int i=0;i<L;i++)printf(" %d",Q[i]);puts("");}}
void orders(vector<array<int,3>>&p,size_t i){if(i==p.size()){run();return;}auto[a,b,T]=p[i];
 for(int m=2;m<=T+1;m++){ if(m==2)A[a][b]=A[b][a]=0;else{A[a][b]=rnd();A[b][a]=m<=T?mul(four[m],inv(A[a][b])):rnd();}orders(p,i+1);}}
int main(int c,char**v){d=atoi(v[1]);int all=atoi(v[2]),part=atoi(v[3]),of=atoi(v[4]);L=d+2;setup();
 P=((1ull<<61)/1680)*1680+1;while(!prime(P))P-=1680;
 // one fixed primitive 840-th root of unity, so all orders are treated by the same Galois conjugate
 u g;for(;;){g=pw(rnd(),(P-1)/840);bool ok=true;for(int q:{2,3,5,7})if(pw(g,840/q)==1)ok=false;if(ok)break;}
 for(int m=3;m<=8;m++){u z=pw(g,840/m);four[m]=add(2,add(z,inv(z)));}
 // bound: explicit f-vector of the dual stacked polytope with d+2 facets = simplex cut once = prism over a (d-1)-simplex.
 // flags of the prism face lattice are counted directly.
 {vector<pair<int,int>> F;for(int S=1;S<1<<d;S++)for(int e=1;e<=3;e++)F.push_back({S,e}); auto rk=[](pair<int,int>x){return __builtin_popcount(x.first)+(x.second==3)-0;};
  vector<ll> f(1<<d);function<void(int,pair<int,int>,int)> go=[&](int S,pair<int,int> x,int r){f[S]++;for(auto&y:F){int q=rk(y);if(q>r&&q<=d&&(x.first&y.first)==x.first&&(x.second&y.second)==x.second)go(S|1<<(q-1),y,q);}};go(0,{0,0},0);
  auto r=cd(f);for(size_t j=0;j<cw.size();j++)bnd[cw[j]]=r[j];}
 if(c>5){ // control: one word given as digits, all orders infinite
  string w=v[5];n=0;for(int i=0;i<L;i++){Q[i]=w[i]-'0';n=max(n,Q[i]+1);}for(int i=0;i<n;i++)for(int j=0;j<n;j++)A[i][j]=i==j?2:rnd();run();}
 ll num=0; if(c<=5){function<void(int,int)> rec=[&](int i,int mx){if(i==L){int z=0;for(int j=0;j<L;j++)z+=!Q[j];if(!z||(!all&&(z<3||L-z<3)))return;if(num++%of!=part)return;words++;n=mx+1;
   vector<array<int,3>>p;for(int a=0;a<n;a++){A[a][a]=2;for(int b=a+1;b<n;b++){int T=0,last=-1;for(int j=0;j<L;j++)if((Q[j]==a||Q[j]==b)&&Q[j]!=last)T++,last=Q[j];p.push_back({a,b,T});}}orders(p,0);return;}
  for(int x=0;x<=mx+1;x++)if(!i||Q[i-1]!=x){Q[i]=x;rec(i+1,max(mx,x));}};rec(0,0);}
 printf("d=%d all=%d part %d/%d words %lld order-cases %lld reduced %lld violations %lld\n",d,all,part,of,words,cases,red,viol);for(auto&x:cw)printf(" %s max %lld bound %lld;",x.c_str(),best[x],bnd[x]);puts("");}
