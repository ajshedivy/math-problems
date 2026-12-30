// Exact checker, separate from the search code: for EVERY m-set in turn, look up all its t-subsets
// in a table of the t-subsets of blocks. usage: fverify v k t m file
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <set>
#include <algorithm>
using namespace std;
int v,k,t,m; unsigned long long bin[80][16]; vector<bool> hit; int s[16],b[16];
unsigned long long idx(const int*q){unsigned long long r=0;for(int i=0;i<t;i++)r+=bin[q[i]][i+1];return r;} // q increasing, 0-based
void mark(int from,int d,int*q){if(d==t){hit[idx(q)]=true;return;}for(int i=from;i<=k-(t-d);i++){q[d]=b[i];mark(i+1,d+1,q);}}
bool any(int from,int d,int*q){if(d==t)return hit[idx(q)];for(int i=from;i<=m-(t-d);i++){q[d]=s[i];if(any(i+1,d+1,q))return true;}return false;}
int main(int c,char**a){v=atoi(a[1]);k=atoi(a[2]);t=atoi(a[3]);m=atoi(a[4]);for(int n=0;n<80;n++){bin[n][0]=1;for(int r=1;r<16;r++)bin[n][r]=n?bin[n-1][r-1]+bin[n-1][r]:0;}
 hit.assign(bin[v][t],false);FILE*f=fopen(a[5],"r");char line[400];long nb=0;set<vector<int>> seen;int q[16];
 while(fgets(line,400,f)){vector<int> x;char*p=line,*e;while(1){long z=strtol(p,&e,10);if(e==p)break;x.push_back(z-1);p=e;}if(x.empty())continue;sort(x.begin(),x.end());
  if((int)x.size()!=k||x[0]<0||x[k-1]>=v||unique(x.begin(),x.end())!=x.end()){puts("BAD BLOCK INVALID");return 1;}if(!seen.insert(x).second){puts("DUPLICATE INVALID");return 1;}copy(x.begin(),x.end(),b);nb++;mark(0,0,q);}
 unsigned long long n=0,un=0;for(int i=0;i<m;i++)s[i]=i;while(1){n++;if(!any(0,0,q))un++;int i=m-1;while(i>=0&&s[i]==v-m+i)i--;if(i<0)break;s[i]++;for(int j=i+1;j<m;j++)s[j]=s[j-1]+1;}
 if(n!=bin[v][m]){puts("COUNT ERROR INVALID");return 1;}printf("blocks %ld m-sets %llu unmet %llu %s\n",nb,n,un,un?"INVALID":"VALID");return un!=0;}
