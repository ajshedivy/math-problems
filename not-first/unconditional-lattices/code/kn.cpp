// tabu search: max r-colourable induced subgraph of Kneser K(n,k); vs best of conjectured forms A / B
#include <bits/stdc++.h>
using namespace std; int n,k,r; vector<unsigned> V;
int main(int c,char**a){ n=atoi(a[1]);k=atoi(a[2]);r=atoi(a[3]);double T=atof(a[4]); mt19937 g(1);
 for(unsigned m=0;m<(1u<<n);m++) if(__builtin_popcount(m)==k)V.push_back(m); int N=V.size();
 // conj A best (blocks sizes with choices h) by brute force over partitions of n into r parts
 int best=0; vector<int> p(r); string desc; function<void(int,int,int)> rec=[&](int i,int left,int mx){ if(i==r-1){ if(left<1||left>mx)return; p[i]=left; vector<int>h(r,1); while(1){ int cnt=0; for(unsigned S:V){ int off=0;bool in=false; for(int j=0;j<r;j++){ unsigned B=((1u<<p[j])-1)<<off; int t=__builtin_popcount(S&B); if(t>=p[j]-h[j]+1||((S>>off&1)&&t>=h[j])) in=true; off+=p[j];} cnt+=in;} if(cnt>best){best=cnt;desc="";for(int j=0;j<r;j++)desc+=to_string(p[j])+"/"+to_string(h[j])+" ";} int j=0; while(j<r&&++h[j]>(p[j]+1)/2)h[j++]=1; if(j==r)break;} return;} for(int x=min(left,mx);x>=1;x--){p[i]=x;rec(i+1,left-x,x);} };
 rec(0,n,n); printf("n%d k%d r%d N=%d conjA form best=%d (%s)",n,k,r,N,best,desc.c_str()); 
 if(n==2*k+r-1){ long pr=1; for(int i=0;i<r;i++){int s=(k-1)/r+(i<(k-1)%r); long b=1; for(int j=1;j<=s;j++)b=b*(s+1+j)/j; pr*=b;} printf(" conjB value=%ld",N-pr);} 
 vector<vector<int>> adj(N); for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(!(V[i]&V[j]))adj[i].push_back(j);
 int glob=0; auto t0=clock(); while((clock()-t0)/(double)CLOCKS_PER_SEC<T){ vector<int> col(N,-1); vector<vector<int>> cf(N,vector<int>(r)); vector<long> tabu(N); int sz=0; 
  auto un=[&](int v){for(int u:adj[v])cf[u][col[v]]--;col[v]=-1;sz--;}; auto pu=[&](int v,int q){col[v]=q;sz++;for(int u:adj[v])cf[u][q]++;};
  for(long it=1;it<60000;it++){ int bd=1e9,bv=-1,bq=0,ties=0; for(int v=0;v<N;v++)if(col[v]<0)for(int q=0;q<r;q++){int d=cf[v][q]; if(tabu[v]>it&&sz+1-d<=glob)continue; if(d<bd){bd=d;bv=v;bq=q;ties=1;}else if(d==bd&&g()%++ties==0){bv=v;bq=q;} } if(bv<0)break; for(int u:adj[bv])if(col[u]==bq){un(u);tabu[u]=it+7+g()%10;} pu(bv,bq); if(sz>glob)glob=sz; if((it&255)==0&&(clock()-t0)/(double)CLOCKS_PER_SEC>T)break; } }
 printf("  search=%d %s\n",glob,glob>best&&n>=2*k+r?"*** BEATS A":""); }
