// random p-free start sets, compute p-Stanley seq to L, detect modular N via S∩[0,pN) = B+N*{0..p-2}, then exact ordered check
#include <bits/stdc++.h>
using namespace std;
int p,L;
bool exactmod(const vector<int>&B,int N){vector<char>A(N),C(N);for(int b:B)A[b]=1;if(!A[0])return false;
 for(int a:B)for(int d=1;a+(long long)(p-2)*d<N;d++){int j=1;while(j<p-1&&A[a+j*d])j++;if(j==p-1)C[(a+(long long)(p-1)*d)%N]=1;}
 for(int x=0;x<N;x++){if(A[x]&&C[x])return false;if(!A[x]&&!C[x])return false;}
 for(int a:B)for(int d=1;d<N;d++){int j=1;while(j<p&&A[(a+(long long)j*d)%N])j++;if(j==p)return false;}
 return true;}
int main(int c,char**v){p=atoi(v[1]);L=atoi(v[2]);int W=atoi(v[3]),K=atoi(v[4]),trials=atoi(v[5]);mt19937 g(atoi(v[6]));
 set<pair<int,int>> found;
 vector<char> in(L);
 for(int tr=0;tr<trials;tr++){fill(in.begin(),in.end(),0);vector<int>S;
  // random p-free start in [0,W) with 0, size<=K
  in[0]=1;S.push_back(0);int k=1+g()%K;
  vector<int>cand;for(int i=1;i<W;i++)cand.push_back(i);shuffle(cand.begin(),cand.end(),g);
  for(int x:cand){if((int)S.size()>=k)break;in[x]=1;bool bad=false;
    // check any p-AP containing x within set
    for(int a=0;a<W&&!bad;a++)if(in[a])for(int d=1;a+(p-1)*d<W&&!bad;d++){bool all=true,has=false;for(int j=0;j<p;j++){int y=a+j*d;if(!in[y]){all=false;break;}if(y==x)has=true;}if(all&&has)bad=true;}
    if(bad)in[x]=0;else S.push_back(x);}
  sort(S.begin(),S.end());int m=S.back();
  for(int x=m+1;x<L;x++){bool ok=true;for(int d=1;(p-1)*d<=x;d++){int j=1;while(j<p&&in[x-j*d])j++;if(j==p){ok=false;break;}}if(ok){in[x]=1;S.push_back(x);}}
  // detect N
  for(int N=m+1;(long long)p*N<=L;N++){bool ok=true;
    for(int x=N;x<p*N&&ok;x++){int q=x/N,r=x%N;bool want=(q<=p-2)&&in[r];if(in[x]!=want)ok=false;}
    if(ok){vector<int>B;for(int x=0;x<N;x++)if(in[x])B.push_back(x);
      if(exactmod(B,N)){auto key=make_pair((int)B.size(),N);if(!found.count(key)){found.insert(key);printf("size %d N %d start",(int)B.size(),N);for(int i=0;i<k&&i<(int)S.size();i++)printf(" %d",S[i]);printf("\n");fflush(stdout);}break;}}
  }}
}
