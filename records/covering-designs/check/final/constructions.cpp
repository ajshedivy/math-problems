// Closure of published sizes under standard constructions (upper bounds L(v,k,t,m)).
#include <bits/stdc++.h>
using namespace std; typedef long long ll; const ll INF=4e18/1000000; const int V=64,K=8,MM=12;
ll L[V+1][K+1][K+1][MM+1]; string W[V+1][K+1][K+1][MM+1];
ll Cb(int n,int r){if(r<0||r>n)return 0;ll x=1;for(int i=1;i<=r;i++)x=x*(n-r+i)/i;return x;}
bool upd(int v,int k,int t,int m,ll n,const string&w){if(n<L[v][k][t][m]){L[v][k][t][m]=n;W[v][k][t][m]=w;return true;}return false;}
string N(int v,int k,int t,int m){return "("+to_string(v)+","+to_string(k)+","+to_string(t)+","+to_string(m)+")";}
int main(int c,char**a){
 for(auto&x:L)for(auto&y:x)for(auto&z:y)for(auto&q:z)q=INF;
 for(int v=0;v<=V;v++)for(int k=0;k<=min(v,K);k++)for(int t=0;t<=k;t++)for(int m=t;m<=MM;m++){
   if(t==0)upd(v,k,0,m,1,"one block"); else if(m>v)upd(v,k,t,m,0,"void"); else {upd(v,k,t,m,Cb(v,k),"all blocks"); if(m-(v-k)>=t)upd(v,k,t,m,1,"one block"); if(k==1)upd(v,1,1,m,v-m+1,"singletons");}}
 ifstream f(a[1]);int v,k,t,m;ll n;while(f>>v>>k>>t>>m>>n)upd(v,k,t,m,n,"published");
 for(int it=0;it<8;it++){bool ch=false;
  for(int v=2;v<=V;v++)for(int k=1;k<=min(v,K);k++)for(int t=1;t<=k;t++)for(int m=t;m<=min(v,MM);m++){
   auto u=[&](ll n,string w){ch|=upd(v,k,t,m,n,w);};
   if(v<V)u(L[v+1][k][t][m],"delete a point of "+N(v+1,k,t,m)); if(m>t)u(L[v][k][t][m-1],"from "+N(v,k,t,m-1)); if(k>t)u(L[v][k-1][t][m],"enlarge blocks of "+N(v,k-1,t,m)); if(t<k&&t<m)u(L[v][k][t+1][m],"from "+N(v,k,t+1,m)); if(t<K&&t<k&&m<MM&&m<v)u(L[v][k][t+1][m+1],"from "+N(v,k,t+1,m+1));
   for(int A=1;A<=v/2;A++){int B=v-A;
    // j points of the draw in A. component (k1,t1,m1)x(k-k1,t-t1,m2) handles j in [m1,m-m2]
    int lo=max(0,m-B),hi=min(m,A); vector<ll> d(m+3,INF);vector<string> p(m+3); d[lo]=0; bool hope=true;
    for(int j=lo;j<=hi;j++){ if(d[j]>=L[v][k][t][m])continue;
     for(int t1=max(0,t-min(B,k));t1<=min(t,min(A,j));t1++){int t2=t-t1; for(int k1=max(t1,k-B);k1<=min(k-t2,A);k1++)
       for(int e=j;e<=hi;e++){int m2=m-e; if(m2<t2)break; // covers j..e
         ll x=L[A][k1][t1][j],y=L[B][k-k1][t2][m2]; if(x>=INF||y>=INF||x==0||y==0)continue; if((double)x*y>1e12)continue; ll z=d[j]+x*y; if(z<d[e+1]){d[e+1]=z;p[e+1]=p[j]+(p[j].empty()?"":" + ")+N(A,k1,t1,j)+"x"+N(B,k-k1,t2,m2)+"="+to_string(x*y);}}}}
    if(d[hi+1]<L[v][k][t][m])u(d[hi+1],p[hi+1]);}
  } if(!ch)break; cerr<<"pass "<<it<<"\n";}
 ifstream g(a[2]);string s;while(getline(g,s)){int b;if(sscanf(s.c_str(),"L_%d_%d_%d_%d_%d",&v,&k,&t,&m,&b)!=5)continue;
  printf("%-14s ours %6d derived %6lld %s gap %.1f%% | %s\n",N(v,k,t,m).c_str(),b,L[v][k][t][m],L[v][k][t][m]<=b?"<<BEATEN":"",100.*(L[v][k][t][m]-b)/L[v][k][t][m],W[v][k][t][m].substr(0,230).c_str());}
 // consistency probe
 printf("probe T(9,4,3)=%lld (known 30) T(10,4,3)=%lld (known 43... check) (24,4,4,6)=%lld\n",L[9][3][3][4],L[10][3][3][4],L[24][4][4][6]);
}
