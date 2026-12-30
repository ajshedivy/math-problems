// referee's checker. OST exists through edge xy iff V reachable from {x,y} by adding pairs {v,w} with common nbr in S.
#include <bits/stdc++.h>
using namespace std; typedef unsigned U; int n; U a[20]; vector<U> seen; U stampv=0;
bool dfs(U S,U F){ if(S==F)return true; if(seen[S]==stampv)return false; seen[S]=stampv;
 for(U c=S;c;c&=c-1){U o=a[__builtin_ctz(c)]&~S; for(U p=o;p;p&=p-1)for(U q=p&(p-1);q;q&=q-1) if(dfs(S|(p&-p)|(q&-q),F))return true;} return false;}
bool thr(int x,int y,bool fresh=true){ if(fresh)stampv++; return dfs((1u<<x)|(1u<<y),(1u<<n)-1);}
bool ost(){ stampv++; for(int x=0;x<n;x++)for(int y=0;y<x;y++)if(a[x]>>y&1)if(thr(x,y,false))return true; return false;}
U reach(int s,int x,int y){U R=1u<<s,f=R;while(f){int v=__builtin_ctz(f);f&=f-1;U b=a[v];if(v==x)b&=~(1u<<y);if(v==y)b&=~(1u<<x);b&=~R;R|=b;f|=b;}return R;}
int exc(){ int col[20];fill(col,col+n,-1);col[0]=0;vector<int>q{0};bool bip=true;for(size_t i=0;i<q.size();i++)for(int w=0;w<n;w++)if(a[q[i]]>>w&1){if(col[w]<0)col[w]=1-col[q[i]],q.push_back(w);else if(col[w]==col[q[i]])bip=false;}
 if(bip&&count(col,col+n,0)%2==0)return 1;
 for(int x=0;x<n;x++)for(int y=0;y<x;y++)if(a[x]>>y&1){U R=reach(x,x,y);if(!(R>>y&1)&&__builtin_popcount(R)%2==0)return 2;} return 0;}
bool ore(int k){for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!(a[i]>>j&1)&&__builtin_popcount(a[i])+__builtin_popcount(a[j])<k)return false;return true;}
long tot=0,no=0,bad=0,tri=0,c1=0,c2=0;
void test(){ if(!ore(n-2)||reach(0,-1,-1)!=(1u<<n)-1)return; tot++; bool t=true;for(int x=0;x<n&&t;x++)for(int y=0;y<x;y++)if((a[x]>>y&1)&&!(a[x]&a[y])){t=false;break;} tri+=t;
 bool o=ost();int e=exc(); c1+=e==1;c2+=e==2; if(!o)no++; if(o==(e!=0)||(t&&!o)){bad++;printf("BAD o=%d e=%d tri=%d:",o,e,t);for(int i=0;i<n;i++)printf(" %x",a[i]);puts("");}}
int main(int c,char**v){string m=v[1]; if(m=="g"||m=="t"){string s;while(getline(cin,s)){n=s[0]-63;if(seen.empty())seen.assign(1u<<n,0);memset(a,0,sizeof a);int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1)a[i]|=1u<<j,a[j]|=1u<<i;
   if(m=="g")test(); else {tot++; for(int x=0;x<n;x++)for(int y=0;y<x;y++)if(a[x]>>y&1){bool o=thr(x,y); auto K=[&](){ if(__builtin_popcount(a[0])!=n/2)return false;U B=a[0],A=((1u<<n)-1)&~B;for(int i=0;i<n;i++)if(a[i]!=((A>>i&1)?B:A))return false;return true;};
      bool e=n%4==0&&K(); if(n%4==2){a[x]^=1u<<y;a[y]^=1u<<x;int z=0; e=K();a[x]^=1u<<y;a[y]^=1u<<x;(void)z;} no+=!o; if(o==e){bad++;}}}}}
 else {n=atoi(v[2]);double T=atof(v[3]);mt19937 g(atoi(v[4]));seen.assign(1u<<n,0);auto t0=time(0);auto R=[&]{return g()/4294967296.0;};
  while(time(0)-t0<T){int ty=g()%3,A=1+g()%(n-1);double p=R()*.35;memset(a,0,sizeof a);for(int i=0;i<n;i++)for(int j=0;j<i;j++){bool sm=(i<A)==(j<A);bool e=ty==0?(sm||R()<p*.4):ty==1?(!sm||R()<p):R()<.5+p;if(e)a[i]|=1u<<j,a[j]|=1u<<i;}
   if(!ore(n-2))continue; vector<pair<int,int>>E;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(a[i]>>j&1)E.push_back({i,j});shuffle(E.begin(),E.end(),g);int k=g()%3?E.size():g()%E.size();
   for(int q=0;q<k;q++){auto[i,j]=E[q];a[i]^=1u<<j;a[j]^=1u<<i;if(!ore(n-2)){a[i]^=1u<<j;a[j]^=1u<<i;}} test();}}
 printf("%s n=%d tested %ld noOST %ld BAD %ld alltri %ld bipEven %ld bridge %ld\n",v[1],n,tot,no,bad,tri,c1,c2);}
