// Exhaustive: no (5,4,8)-good graph. All part sizes >=1 (needed: any 3 parts contain a triangle). No solver.
#include <cstdio>
#include <vector>
#include <cstdint>
using namespace std;typedef uint32_t u;
int main(){int S[3][5]={{4,1,1,1,1},{3,2,1,1,1},{2,2,2,1,1}};
for(auto&s:S){int part[8],n=0;for(int i=0;i<5;i++)for(int j=0;j<s[i];j++)part[n++]=i;
 int id[8][8],m=0;for(int a=0;a<8;a++)for(int b=a+1;b<8;b++)if(part[a]!=part[b])id[a][b]=m++;
 vector<u>K4;vector<u>T[5][5];
 for(int a=0;a<8;a++)for(int b=a+1;b<8;b++)for(int c=b+1;c<8;c++){if(part[a]==part[b]||part[b]==part[c]||part[a]==part[c])continue;u t=1u<<id[a][b]|1u<<id[a][c]|1u<<id[b][c];
  for(int p=0;p<5;p++)for(int q=p+1;q<5;q++){bool ok=1;for(int v:{a,b,c})ok&=part[v]!=p&&part[v]!=q;if(ok)T[p][q].push_back(t);}
  for(int d=c+1;d<8;d++)if(part[d]!=part[a]&&part[d]!=part[b]&&part[d]!=part[c])K4.push_back(t|1u<<id[a][d]|1u<<id[b][d]|1u<<id[c][d]);}
 long good=0,free=0;
 for(u g=0;g<(1u<<m);g++){bool f=1;for(u k:K4)if((g&k)==k){f=0;break;}if(!f)continue;free++;
  bool ok=1;for(int p=0;p<5&&ok;p++)for(int q=p+1;q<5&&ok;q++){bool h=0;for(u t:T[p][q])if((g&t)==t){h=1;break;}ok=h;}good+=ok;}
 printf("sizes %d%d%d%d%d pairs %d K4-free %ld good %ld\n",s[0],s[1],s[2],s[3],s[4],m,free,good);}}
