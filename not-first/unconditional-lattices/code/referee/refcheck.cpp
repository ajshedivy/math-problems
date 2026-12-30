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
int main(int c,char**v){ ifstream f(v[1]); f>>N>>d; s.assign(d,vector<int>(N)); for(auto&p:s)for(int&x:p)f>>x; int m;f>>m; cu.resize(N); vector<int> indeg(N);
  for(int i=0;i<m;i++){int a,b;f>>a>>b;cu[a].push_back(b);indeg[b]++;} if(!f) die("parse");
  vector<int> q; for(int i=0;i<N;i++) if(!indeg[i]) q.push_back(i); for(size_t i=0;i<q.size();i++) for(int b:cu[q[i]]) if(!--indeg[b]) q.push_back(b); if((int)q.size()!=N) die("cyclic");
  le.assign(N,vector<char>(N)); for(int i=N-1;i>=0;i--){int x=q[i];le[x][x]=1;for(int b:cu[x])for(int y=0;y<N;y++)if(le[b][y])le[x][y]=1;}
  up.resize(N);dn.resize(N);for(int x=0;x<N;x++)for(int y=0;y<N;y++)if(le[x][y]){up[x].push_back(y);dn[y].push_back(x);}
  int bot=-1,top=-1; for(int x=0;x<N;x++){if((int)up[x].size()==N)bot=x;if((int)dn[x].size()==N)top=x;} if(bot<0||top<0)die("bounded");
  // lattice: every pair has a least upper bound and greatest lower bound
  for(int x=0;x<N;x++)for(int y=x+1;y<N;y++){int j=-1,g=-1;size_t cnt=0,cd=0;for(int z:up[x])if(le[y][z]){cnt++;if(j<0||up[z].size()>up[j].size())j=z;}
    if(up[j].size()!=cnt||!le[y][j]) die("join"); for(int z:dn[x])if(le[z][y]){cd++;if(g<0||dn[z].size()>dn[g].size())g=z;} if(dn[g].size()!=cd) die("meet");}
  // |up(j)|=#common upper bounds and up(j) subset of them => j least; same for meets
  cout<<"lattice ok N="<<N<<" d="<<d<<endl;
  for(int i=0;i<d;i++){bool id=true;for(int x=0;x<N;x++){if(s[i][x]!=x)id=false;if(s[i][s[i][x]]!=x)die("involution");for(int y=0;y<N;y++)if(le[x][y]!=le[s[i][x]][s[i][y]])die("autom");for(int j=0;j<d;j++)if(s[i][s[j][x]]!=s[j][s[i][x]])die("commute");}if(id)die("trivial s");}
  for(int I=0;I<(1<<d);I++){vector<int> L;for(int x=0;x<N;x++){bool a=true;int y=x;for(int i=0;i<d;i++)if(I>>i&1){a&=s[i][x]==x;y=s[i][y];}if(a!=(y==x))die("Fix(s_I)!=L_I");if(a)L.push_back(x);}
    int r=gradedRank(L,bot,top); if(r!=d+1-__builtin_popcount(I))die("rank L_I, I="+to_string(I)+" r="+to_string(r)); cout<<"  I="<<I<<" |L_I|="<<L.size()<<" rank "<<r<<"\n";}
  cout<<"unconditional ok"<<endl;
  map<int,int> cs;for(int x=0;x<N;x++){int S=0;for(int i=0;i<d;i++)if(s[i][x]!=x)S|=1<<i;cs[S]++;}
  for(int S=0;S<(1<<d);S++){cout<<"  support {";for(int i=0;i<d;i++)if(S>>i&1)cout<<i+1;cout<<"} : "<<cs[S]<<(cs[S]?"":"   MISSING")<<"\n";}
  vector<int> rk(N);for(int x:q)for(int b:cu[x])rk[b]=rk[x]+1; for(int x=0;x<N;x++)for(int b:cu[x])if(rk[b]!=rk[x]+1)die("rk");
  for(int a=2;a<c;a++){P=atoi(v[a]);ll n=0,bad=0;for(int x=0;x<N;x++)for(int y:up[x])if(y!=x){vector<int>V;for(int z:up[x])if(z!=x&&z!=y&&le[z][y])V.push_back(z);n++;if(!acyclicBelowTop(V,rk[y]-rk[x]-1)){if(!bad)cout<<"  bad interval "<<x<<" "<<y<<"\n";bad++;}}
    cout<<"CM over GF("<<P<<"): intervals "<<n<<" bad "<<bad<<endl;}
}
