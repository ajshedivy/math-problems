// is there injective v_1..v_n in F2^m with |{v_i+v_j:0<|i-j|<=l}|<=s ? exact DFS, new dimensions introduced canonically
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
int n,l,s,best=0; int v[300]; bool used[1<<12]; bool D[1<<12]; int cnt=0,dim=0; u nodes=0,lim; vector<int> Dl; bool found=false;
int need(int have){int k=0; while((1<<k)<n)k++; return k;}
int K;
void rec(int i){ // i placed
  if(found||nodes>lim) return; nodes++;
  if(i>best){best=i;}
  if(i>=n){found=true;return;}
  // future dims each cost >= min(l,i)
  int rem=max(0,K-dim)*min(l,i);
  if(cnt+rem>s) return;
  auto tryv=[&](int w,int nd){
    if(used[w])return; int c0=cnt; size_t z=Dl.size();
    for(int j=max(0,i-l);j<i;j++){int d=w^v[j]; if(!D[d]){D[d]=1;cnt++;Dl.push_back(d);}}
    if(cnt<=s){int od=dim;dim=nd;v[i]=w;used[w]=1;rec(i+1);used[w]=0;dim=od;}
    while(Dl.size()>z){D[Dl.back()]=0;Dl.pop_back();} cnt=c0;
  };
  if(cnt==s){ size_t z=Dl.size(); for(size_t t=0;t<z&&!found;t++) tryv(v[i-1]^Dl[t],dim); return;}
  for(int w=0;w<(1<<dim)&&!found;w++) tryv(w,dim);
  if(dim<11&&!found) tryv(1<<dim,dim+1);
}
int main(int c,char**a){n=atoi(a[1]);l=atoi(a[2]);s=atoi(a[3]);lim=c>4?atoll(a[4]):~0ull;K=need(0);
 v[0]=0;used[0]=1;rec(1);
 printf("n=%d l=%d s=%d %s best=%d nodes=%llu\n",n,l,s,found?"FOUND":(nodes>lim?"LIMIT":"none"),best,nodes);
 if(found){for(int i=0;i<n;i++)printf("%d ",v[i]);puts("");}
}
