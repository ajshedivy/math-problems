// Second, structurally different W_c program: choose the arc start at every vertex, prune by parity of coverage,
// then split the edges into perfect matchings on each colour's vertex set. stdin graph6; argv[1]=full|above
#include <bits/stdc++.h>
using namespace std; int n,m,t,d[12],ord_[12],st[12],cov[64]; bool A[12][12],used[12][12]; vector<int> back_[12]; int suf[13];
bool match(int c,unsigned S);
bool nextc(int c){ if(c==t)return true; unsigned S=0; for(int v=0;v<n;v++) if((c-st[v]+t)%t<d[v])S|=1u<<v; return match(c,S);}
bool match(int c,unsigned S){ if(!S) return nextc(c+1); int v=__builtin_ctz(S); for(int w=v+1;w<n;w++) if((S>>w&1)&&A[v][w]&&!used[v][w]){used[v][w]=1; if(match(c,S&~(1u<<v)&~(1u<<w)))return true; used[v][w]=0;} return false;}
bool rec(int i){ int need=0; for(int c=0;c<t;c++) need+= cov[c]==0?2:(cov[c]&1); if(need>suf[i])return false;
 if(i==n){ memset(used,0,sizeof used); return nextc(0);}
 int v=ord_[i]; int lim=(i==0||d[v]==t)?1:t; for(int s=0;s<lim;s++){ bool ok=true; for(int w:back_[i]){ int x=((s-st[w])%t+t)%t; if(!(x<d[w]||(t-x)%t<d[v])){ok=false;break;} } if(!ok)continue; st[v]=s; for(int k=0;k<d[v];k++)cov[(s+k)%t]++; bool r=rec(i+1); for(int k=0;k<d[v];k++)cov[(s+k)%t]--; if(r)return true;} return false;}
int main(int c,char**a){ bool full=string(a[1])=="full"; string l; while(cin>>l){ n=l[0]-63; memset(A,0,sizeof A); m=0; int k=0; memset(d,0,sizeof d); for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++) if((l[1+k/6]-63)>>(5-k%6)&1){A[i][j]=A[j][i]=1;m++;d[i]++;d[j]++;}
 int D=*max_element(d,d+n); bool tf=true; for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int q=0;q<j;q++) if(A[i][j]&&A[j][q]&&A[i][q])tf=false;
 vector<char> in(n,0); for(int i=0;i<n;i++){int b=-1,bs=-1; for(int v=0;v<n;v++)if(!in[v]){int q=0;for(int w=0;w<n;w++)if(in[w]&&A[v][w])q++; int sc=(i&&!q)?-1:q*20+d[v]; if(sc>bs){bs=sc;b=v;}} ord_[i]=b;in[b]=1;back_[i].clear();for(int j=0;j<i;j++)if(A[b][ord_[j]])back_[i].push_back(ord_[j]);}
 suf[n]=0; for(int i=n-1;i>=0;i--)suf[i]=suf[i+1]+d[ord_[i]];
 int cap=n>2?(tf?n+D-2:2*n+D-4):m, lo=full?D:(tf?n:2*n-3)+1, W=0; for(t=min(m,cap);t>=lo;t--){memset(cov,0,sizeof cov); if(rec(0)){W=t;break;}}
 printf("%d %d %d %d %d %s\n",n,m,D,tf,W,l.c_str()); fflush(stdout);} }
