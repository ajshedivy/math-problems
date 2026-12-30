// "No OST" survives edge deletion, so any counterexample contains an EDGE-MINIMAL one among connected graphs with
// Ore(n-2) that are neither exceptional type. Sample such minimal graphs: start near an exceptional graph (or random dense), delete edges in random order.
// usage: ost_minimal n seconds seed
#include <bits/stdc++.h>
using namespace std; int n; unsigned a[24],F; 
unsigned comp(int s){unsigned r=1u<<s,f=r;while(f){int v=__builtin_ctz(f);f&=f-1;unsigned b=a[v]&~r;r|=b;f|=b;}return r;}
bool exc(){unsigned A=1,B=0,p=0;while(p!=(A|B)){p=A|B;for(unsigned t=A;t;t&=t-1)B|=a[__builtin_ctz(t)];for(unsigned t=B;t;t&=t-1)A|=a[__builtin_ctz(t)];}
 if(!(A&B)&&__builtin_popcount(A)%2==0)return true;
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)if((a[i]>>j&1)&&!(a[i]&a[j])){a[i]^=1u<<j;a[j]^=1u<<i;unsigned c=comp(i);a[i]^=1u<<j;a[j]^=1u<<i;if(!(c>>j&1)&&__builtin_popcount(c)%2==0)return true;}return false;}
bool ore(){for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!(a[i]>>j&1)&&__builtin_popcount(a[i])+__builtin_popcount(a[j])<n-2)return false;return true;}
vector<unsigned> seen; unsigned st=0;
bool go(unsigned S){if(S==F)return true;if(seen[S]==st)return false;seen[S]=st;for(unsigned c=S;c;c&=c-1){unsigned o=a[__builtin_ctz(c)]&~S;for(unsigned p=o;p;p&=p-1)for(unsigned q=p&(p-1);q;q&=q-1)if(go(S|(p&-p)|(q&-q)))return true;}return false;}
bool ost(){st++;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(a[i]>>j&1)if(go(1u<<i|1u<<j))return true;return false;}
int main(int c,char**v){n=atoi(v[1]);double T=atof(v[2]);mt19937_64 g(atoi(v[3]));F=(1u<<n)-1;seen.assign(1u<<n,0);auto t0=chrono::steady_clock::now();
 long N=0,bad=0,skip=0;map<string,long> h;set<string> ds;auto R=[&]{return (g()>>11)*0x1p-53;};
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){int ty=g()%3,A=ty==0?2*(1+g()%(n/2-1)):1+g()%(n-1);double p=R()*R()*.5;memset(a,0,sizeof a);auto fl=[&](int i,int j){a[i]^=1u<<j;a[j]^=1u<<i;};
  for(int i=0;i<n;i++)for(int j=0;j<i;j++){bool sm=(i<A)==(j<A);if(ty==0?(sm||R()<p):ty==1?(!sm||R()<p):R()<.5+p)fl(i,j);}
  if(!ore()||comp(0)!=F||exc()){skip++;continue;}
  vector<pair<int,int>>E;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(a[i]>>j&1)E.push_back({i,j});shuffle(E.begin(),E.end(),g);
  for(auto&[i,j]:E){fl(i,j);if(!ore()||comp(0)!=F||exc())fl(i,j);}
  N++;vector<int>d;for(int i=0;i<n;i++)d.push_back(__builtin_popcount(a[i]));sort(d.begin(),d.end());string k;for(int x:d)k+=char('a'+x);ds.insert(k);
  if(!ost()){bad++;printf("NO OST n=%d:",n);for(int i=0;i<n;i++)printf(" %x",a[i]);puts("");}}
 printf("n=%d minimal non-exceptional graphs sampled %ld (distinct degree sequences %zu, starts skipped %ld) without OST: %ld\n",n,N,ds.size(),skip,bad);}
