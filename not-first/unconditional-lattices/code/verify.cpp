// Independent verifier: input = N d, d permutations, cover relations. Checks lattice (brute force joins & meets), 
// Definition 1.3 (automorphisms, commuting, Fix(s_I)=L_I, L_I graded of rank d+1-|I|), and CM of every interval mod prime P; prints supports.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; ll P=1000003;
ll pw(ll a,ll e){ll r=1;a%=P;for(;e;e>>=1,a=a*a%P)if(e&1)r=r*a%P;return r;}
int N,d; vector<vector<int>> s; vector<vector<char>> le;
int rankmod(vector<vector<pair<int,ll>>>&rows){ // sparse gaussian elimination, pivot = smallest column
  unordered_map<int,vector<pair<int,ll>>> piv; int r=0;
  for(auto&row0:rows){ map<int,ll> row; for(auto&q:row0) row[q.first]=q.second;
    while(!row.empty()){ auto [c,v]=*row.begin(); auto it=piv.find(c);
      if(it==piv.end()){ ll iv=pw(v,P-2); vector<pair<int,ll>> w; for(auto&q:row) w.push_back({q.first,q.second*iv%P}); piv[c]=w; r++; break;}
      for(auto&q:it->second){ ll nv=((row[q.first]-v*q.second)%P+P)%P; if(nv) row[q.first]=nv; else row.erase(q.first);} } }
  return r; }
int main(int argc,char**argv){ if(argc>2) P=atoll(argv[2]); ifstream f(argv[1]); f>>N>>d; s.assign(d,vector<int>(N)); for(auto&p:s)for(int&x:p)f>>x;
  int C; f>>C; vector<vector<int>> up(N); vector<int> indeg(N); for(int i=0;i<C;i++){int a,b;f>>a>>b;up[a].push_back(b);indeg[b]++;}
  le.assign(N,vector<char>(N)); // reachability by DFS
  for(int a=0;a<N;a++){ vector<int> st{a}; le[a][a]=1; while(!st.empty()){int u=st.back();st.pop_back();for(int v:up[u])if(!le[a][v]){le[a][v]=1;st.push_back(v);}}}
  for(int a=0;a<N;a++)for(int b=0;b<a;b++) if(le[a][b]&&le[b][a]){puts("not antisymmetric");return 1;}
  // lattice
  for(int a=0;a<N;a++)for(int b=0;b<a;b++){ for(int dir=0;dir<2;dir++){ auto L=[&](int x,int y){return dir?le[y][x]:le[x][y];};
      vector<int> ub; for(int c=0;c<N;c++) if(L(a,c)&&L(b,c)) ub.push_back(c);
      if(ub.empty()){puts("no bound");return 1;} int m=ub[0]; for(int c:ub) if(L(c,m)) m=c; for(int c:ub) if(!L(m,c)){printf("not a lattice %d %d\n",a,b);return 1;} } }
  puts("lattice: ok");
  for(int i=0;i<d;i++){ bool nontriv=false; for(int x=0;x<N;x++){ if(s[i][s[i][x]]!=x){puts("not involution");return 1;} nontriv|=s[i][x]!=x; for(int j=0;j<d;j++) if(s[i][s[j][x]]!=s[j][s[i][x]]){puts("noncommuting");return 1;}
      for(int y=0;y<N;y++) if(le[x][y]!=le[s[i][x]][s[i][y]]){puts("not automorphism");return 1;} } if(!nontriv)return 1; }
  for(int I=0;I<(1<<d);I++){ vector<int> E; for(int x=0;x<N;x++){ bool all=true; int g=x; for(int i=0;i<d;i++)if(I>>i&1){ all&=s[i][x]==x; g=s[i][g]; } if((g==x)!=all){puts("Fix(s_I)!=L_I");return 1;} if(all)E.push_back(x);}    
    // longest and shortest maximal chain from the minimum, through covers of the subposet
    sort(E.begin(),E.end(),[&](int a,int b){int ca=0,cb=0;for(int x:E){ca+=le[x][a];cb+=le[x][b];}return ca!=cb?ca<cb:a<b;});
    map<int,int> lo,hi; for(int y:E){ lo[y]=1e9;hi[y]=-1; for(int x:E) if(x!=y&&le[x][y]){ bool cov=true; for(int z:E) if(z!=x&&z!=y&&le[x][z]&&le[z][y]){cov=false;break;} if(cov){lo[y]=min(lo[y],lo[x]+1);hi[y]=max(hi[y],hi[x]+1);} } if(hi[y]<0){lo[y]=hi[y]=0;} 
      if(lo[y]!=hi[y]){puts("not graded");return 1;} }
    if(hi[E.back()]!=d+1-__builtin_popcount(I)){printf("rank wrong I=%d\n",I);return 1;} }
  puts("unconditional (Def 1.3): ok");
  map<int,int> cnt; for(int x=0;x<N;x++){int S=0;for(int i=0;i<d;i++)if(s[i][x]!=x)S|=1<<i;cnt[S]++;}
  for(int S=0;S<(1<<d);S++){printf("supp {");for(int i=0;i<d;i++)if(S>>i&1)printf("%d",i+1);printf("}: %d orbits\n",cnt[S]>>__builtin_popcount(S));}
  // CM: every open interval, no symmetry used
  long nint=0; for(int a=0;a<N;a++)for(int b=0;b<N;b++) if(a!=b&&le[a][b]){ vector<int> V; for(int x=0;x<N;x++) if(x!=a&&x!=b&&le[a][x]&&le[x][b]) V.push_back(x); nint++; if(V.empty())continue;
     vector<map<vector<int>,int>> F(1); F[0][{}]=0; vector<vector<int>> cur; for(int v:V)cur.push_back({v});
     while(!cur.empty()){ map<vector<int>,int> M; for(auto&c:cur){int k=M.size();M[c]=k;} F.push_back(M); vector<vector<int>> nx; for(auto&c:cur)for(int v:V) if(v!=c.back()&&le[c.back()][v]){auto e=c;e.push_back(v);nx.push_back(e);} cur=nx; }
     int prev=0; for(size_t k=0;k<F.size();k++){ int rk=0; if(k+1<F.size()){ vector<vector<pair<int,ll>>> rows; for(auto&[c,id]:F[k+1]){ vector<pair<int,ll>> r; for(size_t j=0;j<c.size();j++){auto e=c;e.erase(e.begin()+j);r.push_back({F[k][e],j%2?P-1:1});} rows.push_back(r);} rk=rankmod(rows);} 
        int h=(int)F[k].size()-prev-rk; if(k+1<F.size()&&h){printf("NOT CM: interval %d %d, H~_%d=%d\n",a,b,(int)k-1,h);return 1;} if(a==0&&b==N-1&&k+1==F.size())printf("top homology of proper part: %d\n",h); prev=rk; } }
  printf("Cohen-Macaulay mod %lld: ok (%ld intervals)\n",P,nint); }
