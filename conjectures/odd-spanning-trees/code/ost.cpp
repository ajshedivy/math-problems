#include <bits/stdc++.h>
using namespace std; typedef unsigned U; int n; U a[20]; mt19937 rg(1);
static bool heur(int tries){ U full=(1u<<n)-1;
 while(tries--){int r=rg()%n; U S=1u<<r, cand=S; bool first=true;
  while(S!=full){ // choose candidate with best outside
   int bv=-1,bk=0; for(U c=cand;c;c&=c-1){int v=__builtin_ctz(c);int k=__builtin_popcount(a[v]&~S); if(first){k=(k&1)?k:k-1;} else k&=~1; if(k<=0)continue; int sc=k*4+rg()%12; if(sc>bk){bk=sc;bv=v;}}
   if(bv<0)break; U o=a[bv]&~S;int k=__builtin_popcount(o); int kk=first?((k&1)?k:k-1):(k&~1); if(kk>2&&rg()%3==0)kk-=2;
   while(k>kk){int d=rg()%k;U t=o;while(d--)t&=t-1;o&=~(t&-t);k--;}
   S|=o;cand|=o;cand&=~(1u<<bv);first=false;}
  if(S==full)return true;}
 return false;}
// exact: T[v] bitset over S: v root, every vertex even # of children
static vector<char> T,G2;
static bool exact(){ U N=1u<<n; T.assign(N*(size_t)n,0); G2.assign(N*(size_t)n,0); // G2[v][A]: some a in A adj v with T[a][A]
 for(U S=1;S<N;S++){int pc=__builtin_popcount(S); if(!(pc&1))continue;
  for(int v=0;v<n;v++)if(S>>v&1){ bool ok=pc==1; if(!ok){U R=S&~(1u<<v); U low=R&-R; // branch A contains low, B another branch, rest T[v]
     U R2=R&~low; for(U x=R2;!ok;x=(x-1)&R2){U A=x|low; if(__builtin_popcount(A)&1 && G2[(size_t)v*N+A]){U Q=R&~A; if(Q){ // even remaining parity handled: rest W=S\A has v with odd # children; choose B containing lowest
         U l2=Q&-Q,Q2=Q&~l2; for(U y=Q2;;y=(y-1)&Q2){U B=y|l2; if((__builtin_popcount(B)&1)&&G2[(size_t)v*N+B]&&T[(size_t)v*N+(S&~A&~B)]){ok=true;break;} if(!y)break;}}} if(!x)break;}}
   if(ok){T[(size_t)v*N+S]=1;}}
  for(int v=0;v<n;v++)if(!(S>>v&1)){for(U c=a[v]&S;c;c&=c-1)if(T[(size_t)__builtin_ctz(c)*N+S]){G2[(size_t)v*N+S]=1;break;}}}
 U F=N-1; for(int r=0;r<n;r++) if(G2[(size_t)r*N+(F&~(1u<<r))])return true; return false;}
static U comp(int s,U ban,int x,int y){U S=1u<<s,f=S;while(f){int v=__builtin_ctz(f);f&=f-1;U nb=a[v]&~ban;if(v==x)nb&=~(1u<<y);if(v==y)nb&=~(1u<<x);nb&=~S;S|=nb;f|=nb;}return S;}
static const char* cls(){ // bipartite even / even bridge
 U A=1,B=0,f=1;bool bip=true;while(f){int v=__builtin_ctz(f);f&=f-1;U&o=(A>>v&1)?B:A;U nw=a[v]&~o;o|=nw;f|=nw&~0u; if(A&B){bip=false;break;}}
 if(bip)return __builtin_popcount(A)%2==0?"bip-even":"BIPODD";
 for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(a[x]>>y&1){U c=comp(x,0,x,y);if(!(c>>y&1)&&__builtin_popcount(c)%2==0)return "bridge";}
 return "COUNTEREXAMPLE";}
int main(int c,char**v){int D=atoi(v[1]);string s;map<string,long>cnt;long tot=0,ore=0;while(getline(cin,s)){n=s[0]-63;tot++;memset(a,0,sizeof a);int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1){a[i]|=1u<<j;a[j]|=1u<<i;}
  bool ok=true;for(int i=0;i<n&&ok;i++)for(int j=0;j<i;j++)if(!(a[i]>>j&1)&&__builtin_popcount(a[i])+__builtin_popcount(a[j])<n-D){ok=false;break;}
  if(!ok)continue;ore++; if(heur(60)||exact())continue; string q=cls();cnt[q]++; if(q[0]=='C'||q=="BIPODD")printf("%s %s\n",q.c_str(),s.c_str());}
 printf("total %ld ore %ld\n",tot,ore);for(auto&p:cnt)printf("%s %ld\n",p.first.c_str(),p.second);}
