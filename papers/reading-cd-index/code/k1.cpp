// Reading's bound for k=1: all Coxeter groups, l=d+2. For every word v (up to renaming; letter 0 = u) the orders m(a,b) are branched on
// only when an alternating factor in a,b that could be a braid move is met. A pair left at "m>=lb" never met such a factor.
#include <bits/stdc++.h>
using namespace std; typedef string W; typedef long long ll;
int d,L; 
struct Br{int a,b,t;};
struct M{int lo[8][8]; bool dec[8][8];};
struct Grp{ const M&m; unordered_map<W,W> nf; // "" = not reduced
 Grp(const M&m):m(m){}
 const W& norm(const W&w){ auto it=nf.find(w); if(it!=nf.end())return it->second;
  vector<W> q{w}; unordered_set<W> seen{w}; bool red=true;
  for(size_t h=0;h<q.size()&&red;h++){ W x=q[h]; int n=x.size();
   for(int i=0;i+1<n;i++) if(x[i]==x[i+1]){red=false;break;}
   if(!red)break;
   for(int i=0;i+1<n;i++){ int a=x[i],b=x[i+1],t=2; while(i+t<n&&x[i+t]==x[i+t-2])t++;
    int p=min(a,b),r=max(a,b); if(m.lo[p][r]>t)continue; if(!m.dec[p][r]) throw Br{p,r,t};
    int k=m.lo[p][r]; W y=x; for(int j=0;j<k;j++) y[i+j]=(j%2?a:b); if(seen.insert(y).second)q.push_back(y);} }
  W r; if(red) r=*min_element(q.begin(),q.end());
  for(auto&x:q) nf[x]=r; return nf[w]; }
 bool low(const W&w){ // some reduced word of v has <=2 letters 0 or <=2 others
  unordered_set<W> seen{w}; vector<W> q{w}; W c=norm(w); int n=w.size();
  for(auto&e:nf) if(e.second==c){int z=count(e.first.begin(),e.first.end(),(char)0); if(z<=2||n-z<=2) return true;}
  return false;}
};
vector<string> cw; map<string,ll> best,sta; ll N=0,skip=0,viol=0,words=0; 
vector<string> gen(int n){ if(n<0)return{}; if(!n)return{""}; vector<string> r; for(auto&s:gen(n-1))r.push_back("c"+s); for(auto&s:gen(n-2))r.push_back("d"+s); return r;}
vector<vector<int>> ex; vector<int> ld;
void setup(){ cw=gen(d); auto lead=[](string s){string r;for(char c:s)r+=c=='c'?"a":"ab";return r;}; sort(cw.begin(),cw.end(),[&](auto&x,auto&y){return lead(x)<lead(y);});
 for(auto&s:cw){ vector<int> v{0}; int pos=0; for(char c:s){vector<int> n; for(int x:v){ if(c=='c'){n.push_back(x);n.push_back(x|1<<pos);} else {n.push_back(x|1<<pos);n.push_back(x|2<<pos);} } pos+=c=='c'?1:2; v=n;} ex.push_back(v);
  string l=lead(s); int x=0; for(int i=0;i<d;i++) if(l[i]=='b')x|=1<<i; ld.push_back(x);} }
vector<ll> cd(vector<ll> h){ for(int i=0;i<d;i++)for(int S=0;S<1<<d;S++)if(S>>i&1)h[S]-=h[S^(1<<i)];
 vector<ll> r; for(size_t j=0;j<cw.size();j++){ll c=h[ld[j]];r.push_back(c);for(int x:ex[j])h[x]-=c;} for(ll x:h)if(x){puts("NOT CD");exit(1);} return r;}
void test(const W&v,const M&m){ Grp G(m); W c=G.norm(v); if(c.empty()||c.size()!=v.size())return; if(G.low(v)){skip++;return;}
 vector<vector<W>> lev(L); lev[L-1]={c}; vector<unordered_map<W,set<W>>> cov(L);
 for(int r=L-1;r>0;r--){ set<W> nx; for(auto&x:lev[r]) for(int i=0;i<=r;i++){W y=x;y.erase(i,1); const W&n=G.norm(y); if(n.size()==y.size()&&n.size()){cov[r][x].insert(n);nx.insert(n);} } lev[r-1].assign(nx.begin(),nx.end()); }
 W u(1,(char)0); vector<vector<int>> id(L); vector<bitset<512>> dn; unordered_map<W,int> ix; 
 for(int r=0;r<L;r++) for(auto&x:lev[r]){ bitset<512> b; bool ok=false; if(r==0) ok=(x==u); else for(auto&y:cov[r][x]) if(ix.count(y)){ok=true;b|=dn[ix[y]];b[ix[y]]=1;} if(ok){ix[x]=dn.size();id[r].push_back(dn.size());dn.push_back(b);} }
 if(dn.size()>=512){puts("big");exit(1);} if(id[0].empty())return;
 vector<ll> f(1<<d); vector<ll> cnt(dn.size());
 function<void(int,int,vector<ll>)> go=[&](int S,int last,vector<ll> c){ ll s=0; for(int y:id[last])s+=c[y]; f[S]=S?s:1; for(int j=last+1;j<=d;j++){vector<ll> n(dn.size()); for(int y:id[j]){ if(!S)n[y]=1; else for(int x:id[last]) if(dn[y][x])n[y]+=c[x];} go(S|1<<(j-1),j,n);} };
 go(0,0,cnt); auto r=cd(f); N++; bool bad=false; for(size_t j=0;j<cw.size();j++){best[cw[j]]=max(best[cw[j]],r[j]); if(r[j]>sta[cw[j]])bad=true;}
 if(bad){ if(viol++<5){printf("VIOLATION v=");for(char x:v)printf("%d",x);for(int a=0;a<8;a++)for(int b=a+1;b<8;b++)if(m.dec[a][b])printf(" m%d%d=%d",a,b,m.lo[a][b]);puts("");} } }
void branch(const W&v,M m){ try{test(v,m);}catch(Br b){ M x=m; x.dec[b.a][b.b]=true; for(int q=m.lo[b.a][b.b];q<=b.t;q++){x.lo[b.a][b.b]=q;branch(v,x);} m.lo[b.a][b.b]=b.t+1; branch(v,m);} }
int main(int c,char**a){ d=atoi(a[1]); int part=atoi(a[2]),of=atoi(a[3]); L=d+2; setup();
 vector<ll> f(1<<d); // dual stacked, l facets: h=(1,2,...,2,1)
 auto C=[&](int n,int k){ll r=1;for(int i=0;i<k;i++)r=r*(n-i)/(i+1);return k<0||k>n?0:r;};
 for(int S=0;S<1<<d;S++){ ll t=1;int prev=-1; for(int i=d;i>=1;i--) if(S>>(d-i)&1){ /* reversed */ if(prev<0){t=0;for(int j=0;j<=i;j++)t+=C(d-j,i-j)*((j==0||j==d)?1:2);} else t*=C(prev,i); prev=i;} f[S]=t; }
 auto s=cd(f); for(size_t j=0;j<cw.size();j++)sta[cw[j]]=s[j];
 M m; for(auto&r:m.lo)for(int&x:r)x=2; memset(m.dec,0,sizeof m.dec);
 ll num=0; function<void(W,int)> rec=[&](W w,int mx){ if((int)w.size()==L){int z=count(w.begin(),w.end(),(char)0); if(z<3||L-z<3)return; W r(w.rbegin(),w.rend()); if(num++%of==part){words++;branch(w,m);} return;}
  for(int x=0;x<=mx+1;x++){ if(w.size()&&w.back()==x)continue; rec(w+(char)x,max(mx,x)); } };
 rec("",0);
 printf("d=%d part %d/%d words %lld group-cases tested %lld, settled by Theorem B step %lld, violations %lld\n",d,part,of,words,N,skip,viol); for(auto&x:cw)printf(" %s max %lld bound %lld;",x.c_str(),best[x],sta[x]); puts("");
}
