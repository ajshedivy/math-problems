// Exact OST counts by a method unlike the other session's: with edge weights e_u e_v (e in {+-1}^n), weighted tree count
// tau(e)=sum_T prod e_v^{deg v}; hence #OST = 2^-n sum_e (prod e_v) tau(e). Also a reachability test as cross-check.
// modes: claim | t22 | t24  (graph6 on stdin)
#include <bits/stdc++.h>
using namespace std; int n; unsigned a[16];
double cnt(){ double tot=0; int m=n-1; for(unsigned e=0;e<(1u<<(n-1));e++){ double M[15][15]; int pr=__builtin_popcount(e)&1;
  auto s=[&](int i){return (e>>i&1)?-1:1;};
  for(int i=0;i<m;i++){int d=__builtin_popcount(a[i])-2*__builtin_popcount(a[i]&e); if(s(i)<0)d=-d; for(int j=0;j<m;j++)M[i][j]=i==j?d:((a[i]>>j&1)?-s(i)*s(j):0);}
  double det=1; for(int c=0;c<m&&det!=0;c++){int p=c;for(int i=c+1;i<m;i++)if(fabs(M[i][c])>fabs(M[p][c]))p=i; if(fabs(M[p][c])<1e-9){det=0;break;} if(p!=c){swap_ranges(M[p],M[p]+m,M[c]);det=-det;} det*=M[c][c]; for(int i=c+1;i<m;i++){double f=M[i][c]/M[c][c]; if(f!=0)for(int j=c;j<m;j++)M[i][j]-=f*M[c][j];}}
  tot+=pr?-det:det;} return tot/(1u<<(n-1)); }   // e and -e contribute equally (n even)
bool reach(){ static vector<char> R; R.assign(1u<<n,0); vector<unsigned> q; for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(a[i]>>j&1){unsigned S=1u<<i|1u<<j;R[S]=1;q.push_back(S);}
  unsigned F=(1u<<n)-1; while(q.size()){unsigned S=q.back();q.pop_back();if(S==F)return true;for(int u=0;u<n;u++)if(S>>u&1){unsigned o=a[u]&~S;for(int i=0;i<n;i++)if(o>>i&1)for(int j=0;j<i;j++)if(o>>j&1){unsigned W=S|1u<<i|1u<<j;if(!R[W]){R[W]=1;q.push_back(W);}}}} return false;}
unsigned comp(int s){unsigned r=1u<<s,p=0;while(p!=r){p=r;for(int i=0;i<n;i++)if(r>>i&1)r|=a[i];}return r;}
int bipA(){ // size of a part if connected bipartite, else -1
  unsigned A=1,B=0,p=0;while(p!=(A|B)){p=A|B;for(int i=0;i<n;i++){if(A>>i&1)B|=a[i];if(B>>i&1)A|=a[i];}} return (A&B)?-1:__builtin_popcount(A);}
bool evbridge(){for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(a[i]>>j&1){a[i]^=1u<<j;a[j]^=1u<<i;unsigned c=comp(i);a[i]^=1u<<j;a[j]^=1u<<i;if(!(c>>j&1)&&__builtin_popcount(c)%2==0)return true;}return false;}
bool kbip(){ // K_{n/2,n/2}?
  int A=bipA(); if(A!=n/2||comp(0)!=(1u<<n)-1)return false; for(int i=0;i<n;i++)if(__builtin_popcount(a[i])!=n/2)return false; return true;}
int main(int c,char**v){string m=v[1],s;long N=0,no=0,bad=0,dis=0,ex=0,bi=0,br=0;while(getline(cin,s)){n=s[0]-63;memset(a,0,sizeof a);int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1){a[i]|=1u<<j;a[j]|=1u<<i;}
 unsigned F=(1u<<n)-1;
 if(m=="claim"){bool ok=comp(0)==F;for(int i=0;i<n&&ok;i++)for(int j=0;j<i;j++)if(!(a[i]>>j&1)&&__builtin_popcount(a[i])+__builtin_popcount(a[j])<n-2)ok=false;if(!ok)continue;N++;double x=cnt();if(fabs(x-round(x))>1e-3)puts("ROUND");bool o=x>.5;if(o!=reach())dis++;int A=bipA();bool b=A>=0&&A%2==0,g=evbridge();bi+=b;br+=g;if(!o)no++;if(o==(b||g)){bad++;printf("BAD %s\n",s.c_str());}}
 else if(m=="t22"){int d=99;for(int i=0;i<n;i++)d=min(d,__builtin_popcount(a[i]));if(d<n/2-1)continue;N++;bool o=reach();if(!o){no++;printf("noOST %s conn=%d bip=%d evbridge=%d\n",s.c_str(),comp(0)==F,comp(0)==F?bipA():-1,(int)evbridge());}}
 else {int d=99;for(int i=0;i<n;i++)d=min(d,__builtin_popcount(a[i]));if(d<n/2)continue;N++;double t=cnt();for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(a[i]>>j&1){bool e=n%4==0&&kbip();a[i]^=1u<<j;a[j]^=1u<<i;double w=cnt();if(n%4==2)e=kbip();a[i]^=1u<<j;a[j]^=1u<<i;bool o=t-w>.5;ex+=e;no+=!o;if(o==e){bad++;printf("BAD %s %d %d\n",s.c_str(),i,j);}}}}
 printf("%s N=%ld noOST=%ld bad=%ld methodsDisagree=%ld exceptEdges=%ld bipEven=%ld evBridge=%ld\n",v[1],N,no,bad,dis,ex,bi,br);}
