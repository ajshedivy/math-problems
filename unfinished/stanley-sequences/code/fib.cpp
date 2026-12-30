// test: A = { m*y+t : t in T, y in S_l + s_t mod p^l }, exact ordered modular check
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int c,char**v){int p=atoi(v[1]),m=atoi(v[2]),l=atoi(v[3]);int trials=atoi(v[4]);int seed=atoi(v[5]);vector<int>T0;for(int i=6;i<c;i++)T0.push_back(atoi(v[i]));
 mt19937 g(seed);int M=1;for(int i=0;i<l;i++)M*=p;int N=m*M;vector<char>S(M);for(int y=0;y<M;y++){int z=y,ok=1;for(int i=0;i<l;i++){if(z%p==p-1)ok=0;z/=p;}S[y]=ok;}
 int best=1e9;for(int tr=0;tr<trials;tr++){int al=g()%(m-1)+1;while(__gcd(al,m)>1)al=g()%(m-1)+1;int b=T0[g()%T0.size()];vector<int>T;for(int t:T0)T.push_back(((ll)al*(t-b)%m+m)%m);
  vector<char>A(N);vector<int>sh;for(int t:T){int s=(tr==0||t==0)?0:g()%(M/p+1);sh.push_back(s);for(int y=0;y<M;y++)if(S[y])A[m*((y+s)%M)+t]=1;}
  vector<char>C(N);for(int a=0;a<N;a++)if(A[a])for(int d=1;a+(ll)(p-2)*d<N;d++){int j=1;while(j<p-1&&A[a+j*d])j++;if(j==p-1)C[(a+(ll)(p-1)*d)%N]=1;}
  int unc=0,both=0;for(int x=0;x<N;x++){if(!A[x]&&!C[x])unc++;if(A[x]&&C[x])both++;}
  if(unc<best||unc==0){best=min(best,unc);printf("tr%d unc=%d both=%d size=%d N=%d T:",tr,unc,both,(int)count(A.begin(),A.end(),1),N);for(size_t i=0;i<T.size();i++)printf("%d+%d ",T[i],sh[i]);puts("");fflush(stdout);if(!unc)break;}
 }}
