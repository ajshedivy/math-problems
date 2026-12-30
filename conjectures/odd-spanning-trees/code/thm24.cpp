// check quoted Theorem 2.4: even n, min deg >= n/2, every edge in an OST except (i) K_{n/2,n/2}, 4|n (ii) n=2 mod 4, G-xy = K_{n/2,n/2}
#include <bits/stdc++.h>
using namespace std;int main(){string s;long g=0,bad=0,exc=0;while(getline(cin,s)){int n=s[0]-63;unsigned a[12]={0};int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1){a[i]|=1u<<j;a[j]|=1u<<i;}
 int m=n*n;for(int i=0;i<n;i++)m=min(m,__builtin_popcount(a[i]));if(m<n/2)continue;g++;
 vector<char>R(1u<<n,0);vector<unsigned>q{(1u<<n)-1};R[q[0]]=1;for(size_t h=0;h<q.size();h++){unsigned S=q[h];if(__builtin_popcount(S)==2)continue;for(int u=0;u<n;u++)if(S>>u&1)for(int v=u+1;v<n;v++)if(S>>v&1&&(a[u]&a[v]&S)){unsigned W=S&~(1u<<u)&~(1u<<v);if(!R[W]){R[W]=1;q.push_back(W);}}}
 auto kb=[&](int x,int y){unsigned b[12];memcpy(b,a,sizeof a);if(x>=0){b[x]&=~(1u<<y);b[y]&=~(1u<<x);}unsigned P=b[0];if(__builtin_popcount(P)!=n/2)return false;for(int i=0;i<n;i++)if(b[i]!=((P>>i&1)?((1u<<n)-1)&~P:P))return false;return true;};
 for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(a[x]>>y&1){bool ost=R[1u<<x|1u<<y];bool ex=n%4==0?kb(-1,-1):kb(x,y);exc+=ex;if(ost==ex){bad++;}}}
 printf("graphs %ld exceptions(edges) %ld mismatches %ld\n",g,exc,bad);}
