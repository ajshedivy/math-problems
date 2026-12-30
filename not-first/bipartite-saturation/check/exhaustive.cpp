// independent exhaustive check: rows as bitmasks, own definition code. args p q
#include <bits/stdc++.h>
using namespace std; typedef unsigned U;
int p,q; 
int main(int c,char**v){p=atoi(v[1]);q=atoi(v[2]);U full=(1u<<q)-1;int M=max(p,q);
 // per (s,t): best over all graphs: [def][s][t]
 vector<vector<array<int,2>>> best(M+2,vector<array<int,2>>(M+2,{999,999}));
 // rows nondecreasing wlog (left vertices interchangeable)
 vector<U> r(p,0);long cnt=0;
 function<void(int,U)> rec=[&](int i,U lo){ if(i<p){for(U x=lo;x<=full;x++){r[i]=x;rec(i+1,x);}return;}
  cnt++;int e=0;for(U x:r)e+=__builtin_popcount(x);
  // com[k] = max common nbrs over k-subsets of rows
  vector<int> com(p+1,-1);vector<U> cap(1u<<p);cap[0]=full;com[0]=q;
  for(U S=1;S<(1u<<p);S++){int l=__builtin_ctz(S);cap[S]=cap[S&(S-1)]&r[l];int k=__builtin_popcount(S);com[k]=max(com[k],__builtin_popcount(cap[S]));}
  // for each nonedge, f[k]= max t-size of biclique using (u,v) with k rows
  vector<vector<int>> F;
  for(int u=0;u<p;u++)for(int w=0;w<q;w++)if(!(r[u]>>w&1)){vector<int>f(p+1,-1);
    for(U S=1;S<(1u<<p);S++)if(S>>u&1){U T=S&~(1u<<u);if(!(cap[T]>>w&1))continue;int k=__builtin_popcount(S);f[k]=max(f[k],__builtin_popcount(cap[S])+1);}
    F.push_back(f);}
  for(int s=1;s<=M;s++)for(int t=s;t<=M;t++){
    bool ok=true;for(auto&f:F){bool a=(s<=p&&f[s]>=t)||(t<=p&&f[t]>=s);if(!a){ok=false;break;}}
    if(!ok)continue; best[s][t][0]=min(best[s][t][0],e);
    bool has=(s<=p&&com[s]>=t)||(t<=p&&com[t]>=s); if(!has)best[s][t][1]=min(best[s][t][1],e);}
 };rec(0,0);
 int P=min(p,q),Q=max(p,q),D=Q-P;printf("p=%d q=%d graphs %ld\n",p,q,cnt);
 for(int s=1;s<=M;s++)for(int t=s;t<=M;t++){int m=s+t-2;int f=D<=t-s? m*P-(m-D)*(m-D)/4:(t-1)*(P-s+1)+(s-1)*Q;
  bool lb=P>=s-1; int v=D<=t-s?(m-D)/2:s-1; bool ub=P-v>=t-s && P>=v && P>=s-1; if(D>t-s) ub=P-(s-1)>=1&&Q-(s-1)>=t-s;
  const char*st="ok"; if(lb&&(best[s][t][0]<f||best[s][t][1]<f))st="LOWER BOUND VIOLATED"; else if(ub&&(best[s][t][0]!=f||best[s][t][1]!=f))st="NOT ATTAINED";
  printf(" s=%d t=%d formula %d anygraph %d free %d inrange %d %s\n",s,t,f,best[s][t][0],best[s][t][1],ub,st);}
}
