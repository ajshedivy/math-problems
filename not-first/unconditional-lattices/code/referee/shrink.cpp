// Independent referee checker, written from arXiv:2612.45590 Def 1.3, S(x), and the CM definition in Sec. 2.
// Input: "N d", d permutations (0-based), "#covers", cover pairs a b (a<b).  usage: refcheck FILE p [p...]
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef vector<pair<int,int>> Col;
int N,d; vector<vector<int>> s; vector<vector<char>> le; vector<vector<int>> up,dn,cu;
ll P; ll inv(ll a){ll r=1,e=P-2;while(e){if(e&1)r=r*a%P;a=a*a%P;e>>=1;}return r;}
void die(string m){cout<<"FAIL: "<<m<<endl;exit(1);}
// grades sub-poset given by list: returns length (rank) if every maximal chain equal, else -1. S must contain bottom & top
int gradedRank(const vector<int>&S,int bot,int top){
  map<int,int> r; vector<int> o=S; sort(o.begin(),o.end(),[&](int a,int b){return dn[a].size()<dn[b].size();});
  r[bot]=0; for(int y:o) if(y!=bot){ vector<int> b; for(int x:o) if(x!=y&&le[x][y]) b.push_back(x);
    int v=-1; for(int x:b){bool c=true; for(int z:b) if(z!=x&&le[x][z]){c=false;break;} if(c){ if(!r.count(x)||r[x]<0) return -1; if(v<0)v=r[x]+1; else if(v!=r[x]+1) return -1; }}
    if(v<0) return -1; r[y]=v;}
  return r[top];}
// reduced cohomology of order complex of the poset on V vanishes below degree n-1 (n = common chain length)?
bool acyclicBelowTop(const vector<int>&V,int n){
  if(n<=0) return V.empty(); if(V.empty()) return false; if(n==1) return true;
  // chains by size; size0 = empty chain
  vector<vector<vector<int>>> ch(n+1); ch[0].push_back({});
  for(int k=0;k<n;k++) for(auto&c:ch[k]) { if(c.empty()) for(int v:V) ch[1].push_back({v}); else for(int v:V) if(v!=c.back()&&le[c.back()][v]) {auto e=c;e.push_back(v);ch[k+1].push_back(e);} }
  vector<char> cleared(1,0);
  for(int k=0;k<n;k++){ // coboundary from size k to size k+1
    map<vector<int>,int> id; for(size_t i=0;i<ch[k].size();i++) id[ch[k][i]]=i;
    vector<Col> C(ch[k].size());
    for(size_t j=0;j<ch[k+1].size();j++) for(int t=0;t<=k;t++){auto f=ch[k+1][j];f.erase(f.begin()+t);C[id[f]].push_back({(int)j,(t&1)?(int)(P-1):1});}
    vector<int> piv(ch[k+1].size(),-1); vector<char> nc(ch[k+1].size(),0);
    for(size_t i=0;i<C.size();i++){ if(cleared[i]) {C[i].clear();continue;}
      map<int,ll> w; for(auto&e:C[i]) w[e.first]=(w[e.first]+e.second)%P;
      for(auto it=w.begin();it!=w.end();) if(it->second==0) it=w.erase(it); else ++it;
      while(!w.empty()&&piv[w.begin()->first]>=0){ auto&c=C[piv[w.begin()->first]]; ll q=(P-w.begin()->second)*inv(c[0].second)%P;
        for(auto&e:c){auto it=w.emplace(e.first,0).first; it->second=(it->second+q*e.second)%P; if(!it->second) w.erase(it);} }
      if(w.empty()) return false; // a nonzero cocycle class in degree k-1 < n-1
      C[i].clear(); for(auto&e:w) C[i].push_back({e.first,(int)e.second}); piv[C[i][0].first]=i; nc[C[i][0].first]=1; }
    cleared=nc; }
  return true;}

// greedy orbit deletion; every accepted step re-tests lattice, Def 1.3, missing {1,2,3}, CM over GF(2)
vector<vector<char>> LE; vector<vector<int>> SS;
bool good(const vector<int>&K){ int n=K.size(); vector<int> ix(LE.size(),-1); for(int i=0;i<n;i++)ix[K[i]]=i;
  N=n; le.assign(n,vector<char>(n)); up.assign(n,{});dn.assign(n,{}); for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(LE[K[i]][K[j]]){le[i][j]=1;up[i].push_back(j);dn[j].push_back(i);}
  s.assign(d,vector<int>(n)); for(int i=0;i<d;i++)for(int x=0;x<n;x++){s[i][x]=ix[SS[i][K[x]]];if(s[i][x]<0)return false;}
  int bot=-1,top=-1;for(int x=0;x<n;x++){if((int)up[x].size()==n)bot=x;if((int)dn[x].size()==n)top=x;} if(bot<0||top<0)return false;
  vector<int> o(n),rk(n,-1);iota(o.begin(),o.end(),0);sort(o.begin(),o.end(),[&](int a,int b){return dn[a].size()<dn[b].size();});rk[bot]=0;
  for(int y:o)if(y!=bot){int v=-1;for(int x:dn[y])if(x!=y){bool c=true;for(int z:up[x])if(z!=x&&z!=y&&le[z][y]){c=false;break;}if(c){if(v<0)v=rk[x]+1;else if(v!=rk[x]+1)return false;}}rk[y]=v;}
  if(rk[top]!=d+1)return false;
  for(int I=1;I<(1<<d);I++){vector<int>L;for(int x=0;x<n;x++){bool a=true;int y=x;for(int i=0;i<d;i++)if(I>>i&1){a&=s[i][x]==x;y=s[i][y];}if(a!=(y==x))return false;if(a)L.push_back(x);}if(gradedRank(L,bot,top)!=d+1-__builtin_popcount(I))return false;}
  for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){int j=-1;size_t c=0;for(int z:up[x])if(le[y][z]){c++;if(j<0||up[z].size()>up[j].size())j=z;}if(up[j].size()!=c)return false;}
  for(int y=top,x=0;x<n;x++)if(x!=y){vector<int>V;for(int z:up[x])if(z!=x&&z!=y)V.push_back(z);if(!acyclicBelowTop(V,rk[y]-rk[x]-1))return false;}
  for(int x=0;x<n;x++)for(int y:up[x])if(y!=x&&y!=top){vector<int>V;for(int z:up[x])if(z!=x&&z!=y&&le[z][y])V.push_back(z);if(!acyclicBelowTop(V,rk[y]-rk[x]-1))return false;}
  for(int x=0;x<n;x++)if(s[0][x]!=x&&s[1][x]!=x&&s[2][x]!=x&&s[3][x]==x)return false;
  return true;}
int main(int c,char**v){P=2; int secs=atoi(v[2]); ifstream f(v[1]);f>>N>>d;s.assign(d,vector<int>(N));for(auto&p:s)for(int&x:p)f>>x;int m;f>>m;cu.resize(N);for(int i=0;i<m;i++){int a,b;f>>a>>b;cu[a].push_back(b);}
  LE.assign(N,vector<char>(N));for(int x=0;x<N;x++){vector<int>q={x};LE[x][x]=1;while(!q.empty()){int y=q.back();q.pop_back();for(int b:cu[y])if(!LE[x][b]){LE[x][b]=1;q.push_back(b);}}}
  SS=s;int N0=N;vector<int>orb(N0,-1);vector<vector<int>>O;for(int x=0;x<N0;x++)if(orb[x]<0){vector<int>q={x};orb[x]=O.size();for(size_t i=0;i<q.size();i++)for(int j=0;j<d;j++){int y=SS[j][q[i]];if(orb[y]<0){orb[y]=O.size();q.push_back(y);}}O.push_back(q);}
  vector<int> all(N0);iota(all.begin(),all.end(),0);cout<<"start "<<N0<<" orbits "<<O.size()<<" good "<<good(all)<<endl;
  time_t t0=time(0);size_t best=1e9;for(int seed=1;time(0)-t0<secs;seed++){mt19937 g(seed);vector<char>in(O.size(),1);auto keep=[&]{vector<int>K;for(int x=0;x<N0;x++)if(in[orb[x]])K.push_back(x);return K;};
    bool ch=true;while(ch&&time(0)-t0<secs){ch=false;vector<int>p(O.size());iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),g);for(int o:p)if(in[o]&&O[o].size()>1){in[o]=0;if(good(keep()))ch=true;else in[o]=1;if(time(0)-t0>=secs)break;}}
    auto K=keep();if(K.size()<best){best=K.size();cout<<"seed "<<seed<<" size "<<best<<endl;ofstream w(v[3]);vector<int>ix(N0,-1);for(size_t i=0;i<K.size();i++)ix[K[i]]=i;w<<K.size()<<" "<<d<<"\n";for(int i=0;i<d;i++){for(int x:K)w<<ix[SS[i][x]]<<" ";w<<"\n";}
      vector<pair<int,int>>cv;for(int x:K)for(int y:K)if(x!=y&&LE[x][y]){bool k=true;for(int z:K)if(z!=x&&z!=y&&LE[x][z]&&LE[z][y]){k=false;break;}if(k)cv.push_back({ix[x],ix[y]});}w<<cv.size()<<"\n";for(auto&e:cv)w<<e.first<<" "<<e.second<<"\n";}}
}
