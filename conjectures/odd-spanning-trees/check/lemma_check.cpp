// Runs the two replacement proofs in REPORT.md as algorithms on random graphs and validates every tree.
// P: edge theorem (min degree >= n/2). Q: the sx=sy, |Z|=2 case. usage: lemma_check P|Q n seconds seed
#include <bits/stdc++.h>
using namespace std; int n; typedef vector<set<int>> T; bool M[24][24]; mt19937 g;
#define CHECK(c) do{if(!(c)){printf("FAILED line %d n=%d\n",__LINE__,n);for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(M[i][j])printf("%d-%d ",j,i);puts("");exit(1);}}while(0)
map<string,long> cnt;
bool valid(const T&t,int x,int y){int e=0;for(int i=0;i<n;i++){if(t[i].size()%2==0)return false;for(int j:t[i]){if(!M[i][j]||!t[j].count(i))return false;e++;}}if(e!=2*(n-1)||(x>=0&&!t[x].count(y)))return false;vector<int>q{0};vector<char>s(n,0);s[0]=1;for(size_t i=0;i<q.size();i++)for(int j:t[q[i]])if(!s[j])s[j]=1,q.push_back(j);return (int)q.size()==n;}
void ad(T&t,int a,int b){t[a].insert(b);t[b].insert(a);} void rm(T&t,int a,int b){t[a].erase(b);t[b].erase(a);}
bool KB(){vector<int>A,B;for(int i=0;i<n;i++)(M[0][i]?B:A).push_back(i);if((int)A.size()!=n/2)return false;for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j&&M[i][j]!=(M[0][i]!=M[0][j]))return false;return true;}
int R(int k){return g()%k;}
void P(){ // random graph with min degree n/2, usually edge-minimal
 int ty=R(4),h=n/2;double p=R(100)/250.0;memset(M,0,sizeof M);for(int i=0;i<n;i++)for(int j=0;j<i;j++){bool sm=(i<h)==(j<h);bool e=ty==0?(sm||i-h==j||R(1000)<p*300):ty==1?(!sm||R(1000)<p*200):ty==2?(!sm||(i==1&&j==0)||(R(60)==0)):R(1000)<600+p*600;M[i][j]=M[j][i]=e;}
 vector<int>d(n,0);for(int i=0;i<n;i++)for(int j=0;j<n;j++)d[i]+=M[i][j];if(*min_element(d.begin(),d.end())<h){cnt["skip"]++;return;}
 if(R(2)){vector<pair<int,int>>E;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(M[i][j])E.push_back({i,j});shuffle(E.begin(),E.end(),g);for(auto[i,j]:E)if(d[i]>h&&d[j]>h){M[i][j]=M[j][i]=0;d[i]--;d[j]--;}}
 vector<int>pm(n);iota(pm.begin(),pm.end(),0);shuffle(pm.begin(),pm.end(),g);int x=-1,y=-1;for(int i:pm)for(int j:pm)if(M[i][j]&&x<0)x=i,y=j;
 T t(n);vector<char>in(n,0);in[x]=in[y]=1;ad(t,x,y);int sz=2;
 for(bool go=true;go;){go=false;shuffle(pm.begin(),pm.end(),g);for(int u:pm)if(in[u]){vector<int>o;for(int w:pm)if(M[u][w]&&!in[w])o.push_back(w);if(o.size()>1){ad(t,u,o[0]);ad(t,u,o[1]);in[o[0]]=in[o[1]]=1;sz+=2;go=true;break;}}}
 int r=n-sz; bool ex=n%4==0&&KB(); if(n%4==2){M[x][y]=M[y][x]=0;ex=KB();M[x][y]=M[y][x]=1;}
 if(!r){CHECK(!ex);CHECK(valid(t,x,y));cnt["grown fully"]++;return;}
 CHECK(r==2||r==n/2);
 if(r!=2){ // two cliques + perfect matching
  int m=n/2;auto mate=[&](int u){int c=0,w=-1;for(int j=0;j<n;j++)if(M[u][j]&&in[j]!=in[u])c++,w=j;CHECK(c==1);return w;};for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(in[i]==in[j])CHECK(M[i][j]);
  int x1=mate(x),y1=mate(y),w=-1;for(int i=0;i<n;i++)if(in[i]&&i!=x&&i!=y)w=i;CHECK(m>=4&&w>=0);t=T(n);ad(t,x,y);ad(t,x,x1);ad(t,y,y1);ad(t,y,w);for(int i=0;i<n;i++){if(in[i]&&i!=x&&i!=y&&i!=w)ad(t,x,i);if(!in[i]&&i!=x1&&i!=y1)ad(t,x1,i);}CHECK(!ex&&valid(t,x,y));cnt["r=n/2"]++;return;}
 int v=-1,w=-1;for(int i=0;i<n;i++)if(!in[i])(v<0?v:w)=i;CHECK(M[v][w]);vector<int>sd(n);for(int i=0;i<n;i++)if(in[i]){CHECK(M[i][v]!=M[i][w]);sd[i]=M[i][w];}
 for(int a=0;a<n;a++)for(int b:t[a])if(in[a]&&b<a&&sd[a]==sd[b]&&!(min(a,b)==min(x,y)&&max(a,b)==max(x,y))){int c=sd[a]?w:v,o=v+w-c;rm(t,a,b);ad(t,a,c);ad(t,c,b);ad(t,c,o);CHECK(!ex&&valid(t,x,y));cnt["r=2 inner tree edge"]++;return;}
 for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(a!=b&&in[a]&&in[b]&&M[a][b]&&sd[a]==sd[b]&&!(min(a,b)==min(x,y)&&max(a,b)==max(x,y))){ // add ab, cut cycle edge at a
   vector<int>pa(n,-1),q{b};pa[b]=b;for(size_t i=0;i<q.size();i++)for(int j:t[q[i]])if(pa[j]<0)pa[j]=q[i],q.push_back(j);int c=pa[a];if(sd[c]==sd[a])continue; if(min(a,c)==min(x,y)&&max(a,c)==max(x,y))continue;
   rm(t,a,c);ad(t,a,b);ad(t,b,sd[b]?w:v);ad(t,c,sd[c]?w:v);CHECK(!ex&&valid(t,x,y));cnt["r=2 swap"]++;return;}
 CHECK(ex);cnt["exception"]++;}
// Q: vertices x=0,y=1,X=2..k+1,Y=k+2..2k+1,z,z'
void Q(){int k=(n-4)/2,z=2*k+2,z1=2*k+3;memset(M,0,sizeof M);auto se=[&](int a,int b,bool e){M[a][b]=M[b][a]=e;};auto sd=[&](int u){return u<k+2?0:1;};
 int ty=R(5);double p=R(100)/100.0;auto B=[&](double q){return R(10000)<q*10000;};int same=ty==0?100:ty==1?0:ty==2?R(100):50+R(50),cr=ty==0?R(12):ty==1?100-R(12):ty==2?R(100):50+R(50);
 se(0,1,1);for(int i=2;i<z;i++)se(sd(i),i,1);for(int i=2;i<z;i++)for(int j=2;j<i;j++)se(i,j,R(100)<(sd(i)==sd(j)?same:cr));
 for(int q:{z,z1}){int f=R(4);for(int i=2;i<z;i++)se(q,i,f==0?B(p):f==1?(sd(i)==0?B(.97):B(.1)):f==2?(sd(i)==1?B(.97):B(.1)):B(.7));}se(z,z1,R(4)>0);
 vector<int>d(n,0);for(int i=0;i<n;i++)for(int j=0;j<n;j++)d[i]+=M[i][j];
 // repair random deficits by adding edges inside S, then thin to near-minimal
 for(int it=0;it<400;it++){int i=2+R(n-2),j=2+R(n-2);if(i==j||M[i][j])continue;int ni=i<z?k+1:k+1,nj=k+1;if(d[i]<ni||d[j]<nj){se(i,j,1);d[i]++;d[j]++;}}
 for(int i=2;i<n;i++)if(d[i]<k+1){cnt["skip"]++;return;}
 if(R(2)){vector<pair<int,int>>E;for(int i=2;i<n;i++)for(int j=2;j<i;j++)if(M[i][j])E.push_back({i,j});shuffle(E.begin(),E.end(),g);for(auto[i,j]:E)if(d[i]>k+1&&d[j]>k+1){se(i,j,0);d[i]--;d[j]--;}}
 T b(n);ad(b,0,1);for(int i=2;i<z;i++)ad(b,sd(i),i);
 auto mv=[&](T&t,int u,int v){if(v<z)rm(t,sd(v),v);ad(t,u,v);};
 #define D for
 auto fin=[&](T&t,const char*s){CHECK(valid(t,0,1));cnt[s]++;};
 vector<int>o(z-2);iota(o.begin(),o.end(),2);shuffle(o.begin(),o.end(),g);int c0=-1;for(int c:o)if(M[c][z]&&M[c][z1])c0=c;
 if(k%2==0){if(c0>=0){T t=b;mv(t,c0,z);mv(t,c0,z1);return fin(t,"even: common");}
  CHECK(M[z][z1]);for(int s:{z,z1})for(int u:o)if(M[u][s])for(int p:o)if(p!=u&&M[u][p])for(int q:o)if(q!=u&&q!=p&&M[s][q]&&sd(q)==sd(p)){T t=b;mv(t,u,s);mv(t,u,p);mv(t,s,z+z1-s);mv(t,s,q);return fin(t,"even: chain");}
  for(int i:o){CHECK(M[z][i]!=M[z1][i]);for(int j:o)if(sd(i)==sd(j))CHECK(!M[i][j]&&M[z][i]==M[z][j]);}cnt["even: bipartite exception"]++;return;}
 if(c0>=0){for(int u:o)for(int p:o)if(sd(p)==0&&M[u][p])for(int q:o)if(sd(q)==1&&M[u][q]&&u!=p&&u!=q){T t=b;mv(t,u,p);mv(t,u,q);mv(t,c0,z);mv(t,c0,z1);return fin(t,"odd: O1");}
  for(int s:{z,z1})for(int c:o)if(M[c][z]&&M[c][z1])for(int p:o)if(sd(p)==0&&p!=c&&M[s][p])for(int q:o)if(sd(q)==1&&q!=c&&M[s][q]){T t=b;mv(t,c,z);mv(t,c,z1);mv(t,s,p);mv(t,s,q);return fin(t,"odd: O2");}}
 CHECK(M[z][z1]);for(int s:{z,z1})for(int c:o)if(M[c][s])for(int p:o)if(p!=c&&M[c][p])for(int q:o)if(q!=c&&M[s][q]&&sd(q)!=sd(p)){T t=b;mv(t,c,s);mv(t,c,p);mv(t,s,z+z1-s);mv(t,s,q);return fin(t,"odd: O3");}
 if(c0<0){for(int i:o)for(int j:o)if(i!=j)CHECK(M[i][j]==(sd(i)==sd(j)));T t(n);ad(t,0,1);for(int q:{0,1}){int f=q?k+2:2,m=M[f][z]?z:z1;ad(t,q,f);ad(t,q,f+1);for(int i=f+2;i<f+k;i++)ad(t,f,i);ad(t,f,m);}return fin(t,"odd: two near-cliques");}
 int S=sd(c0);for(int i:o){CHECK(M[z][i]==(sd(i)==S)&&M[z1][i]==(sd(i)==S));for(int j:o)if(sd(i)!=sd(j))CHECK(!M[i][j]);}cnt["odd: bridge exception"]++;}
int main(int c,char**v){n=atoi(v[2]);g.seed(atoi(v[4]));auto t0=time(0);double L=atof(v[3]);while(time(0)-t0<L)for(int i=0;i<200;i++)v[1][0]=='P'?P():Q();printf("%s n=%d ok:",v[1],n);for(auto&p:cnt)printf(" [%s %ld]",p.first.c_str(),p.second);puts("");}
