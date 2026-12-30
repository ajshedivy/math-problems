// independent: OST iff V reduces to an edge by repeatedly deleting two vertices having a common neighbour left (reverse of attaching 2 leaves). DFS with memo.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <string>
#include <random>
#include <iostream>
#include <functional>
using namespace std; int n; bool M[16][16]; vector<char> seen;
bool red(unsigned S,int k){ if(k==2){int v[2],c=0;for(int i=0;i<n;i++)if(S>>i&1)v[c++]=i;return M[v[0]][v[1]];}
 if(seen[S])return false;seen[S]=1;
 for(int u=0;u<n;u++)if(S>>u&1)for(int v=u+1;v<n;v++)if(S>>v&1){bool cm=false;for(int c=0;c<n&&!cm;c++)if(c!=u&&c!=v&&(S>>c&1)&&M[u][c]&&M[v][c])cm=true; if(cm&&red(S&~(1u<<u)&~(1u<<v),k-2))return true;}
 return false;}
bool hasOST(){seen.assign(1u<<n,0);return red((1u<<n)-1,n);}
int deg(int v){int d=0;for(int i=0;i<n;i++)d+=M[v][i];return d;}
bool conn(int bx,int by,int&sz){vector<int>q{bx<0?0:bx};vector<char>s(n,0);s[q[0]]=1;for(size_t i=0;i<q.size();i++)for(int j=0;j<n;j++)if(M[q[i]][j]&&!s[j]&&!((q[i]==bx&&j==by)||(q[i]==by&&j==bx))){s[j]=1;q.push_back(j);}sz=q.size();return sz==n;}
string cls(){int sz;vector<int>c(n,-1);c[0]=0;vector<int>q{0};bool bip=true;for(size_t i=0;i<q.size();i++)for(int j=0;j<n;j++)if(M[q[i]][j]){if(c[j]<0){c[j]=1-c[q[i]];q.push_back(j);}else if(c[j]==c[q[i]])bip=false;}
 int z=0;for(int x:c)z+=x==0; if(bip&&z%2==0)return "bip"; for(int x=0;x<n;x++)for(int y=0;y<x;y++)if(M[x][y]&&!conn(x,y,sz)&&sz%2==0)return "bridge"; return "COUNTER";}
bool ore(int D){vector<int>d(n);for(int i=0;i<n;i++)d[i]=deg(i);for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!M[i][j]&&d[i]+d[j]<n-D)return false;return true;}
int main(int c,char**v){int D=atoi(v[2]);map<string,long>cnt;
 if(v[1][0]=='s'){string s;while(getline(cin,s)){n=s[0]-63;int k=0;for(int j=0;j<n;j++){M[j][j]=0;for(int i=0;i<j;i++,k++)M[i][j]=M[j][i]=(s[1+k/6]-63)>>(5-k%6)&1;} if(!ore(D))continue;cnt["ore"]++;if(!hasOST()){string q=cls();cnt[q]++;if(q=="COUNTER")puts(s.c_str());}}}
 else{n=atoi(v[1]+1);long N=atol(v[3]);mt19937 g(atoi(v[4]));for(long t=0;t<N;t++){ // start from structured dense graph, delete edges randomly while Ore holds
   int ty=g()%4,a=1+g()%(n-1);double p=(g()%100)/100.0,p2=(g()%30)/100.0;for(int i=0;i<n;i++){M[i][i]=0;for(int j=0;j<i;j++){bool same=(i<a)==(j<a);bool e; if(ty==0)e=same||g()%1000<200*p; else if(ty==1)e=!same||g()%1000<1000*p2; else if(ty==2)e=true; else e=g()%1000<600+400*p; M[i][j]=M[j][i]=e;}}
   int sz; if(!ore(D)||!conn(-1,-1,sz)){cnt["skip"]++;continue;}
   vector<pair<int,int>>E;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(M[i][j])E.push_back({i,j});for(size_t i=E.size();i>1;i--)swap(E[i-1],E[g()%i]);
   for(auto&e:E){int x=e.first,y=e.second;M[x][y]=M[y][x]=0;if(!ore(D)||!conn(-1,-1,sz))M[x][y]=M[y][x]=1;}
   cnt["ore"]++;if(!hasOST()){string q=cls();cnt[q]++;if(q=="COUNTER"){printf("CE n=%d:",n);for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(M[i][j])printf(" %d-%d",j,i);puts("");}}}}
 for(auto&p:cnt)printf("%s %ld\n",p.first.c_str(),p.second);}
