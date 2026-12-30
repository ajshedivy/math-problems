#include <bits/stdc++.h>
using namespace std; typedef vector<int> W; mt19937_64 rng;
int n; 
double eval(const vector<W>&ws,vector<int>*fam=nullptr){ // delta
  static vector<char> in; static vector<double> f,g; int M=1<<n; in.assign(M,0); vector<int> L={0}; in[0]=1;
  for(auto&w:ws){ // unions: add prefix chain; closure under union incremental
    vector<int> pre; int s=0; for(int x:w){s|=1<<x;pre.push_back(s);}
    int sz=L.size(); for(int i=0;i<sz;i++) for(int p:pre){int u=L[i]|p; if(!in[u]){in[u]=1;L.push_back(u);}}
  }
  sort(L.begin(),L.end()); f.assign(M,0); g.assign(M,0); f[0]=1; g[M-1]=1;
  for(int s:L) for(int x=0;x<n;x++) if(!(s>>x&1)&&in[s|1<<x]) f[s|1<<x]+=f[s];
  double c[12][12]={}; double N=f[M-1]; if(N<1.5) return 1;
  for(int i=L.size()-1;i>=0;i--){int s=L[i]; for(int x=0;x<n;x++) if(!(s>>x&1)&&in[s|1<<x]){ g[s]+=g[s|1<<x]; double p=f[s]*g[s|1<<x]; for(int y=0;y<n;y++) if(y!=x&&!(s>>y&1)) c[x][y]+=p; }}
  double d=0,q=0; for(int x=0;x<n;x++)for(int y=0;y<x;y++){double m=min(c[x][y],c[y][x])/N; if(m>d)d=m; q+=m*m;} if(fam)*fam=L;
  return d; }
int main(int a,char**v){ n=atoi(v[1]); int m=atoi(v[2]); double T=atof(v[3]); rng.seed(atoi(v[4])); double best=1; auto t0=chrono::steady_clock::now(); long it=0;
  auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  while(el()<T){ vector<W> ws(m); for(auto&w:ws){w.resize(n);iota(w.begin(),w.end(),0); int k=rng()%(2*n); for(int j=0;j<k;j++){int i=rng()%(n-1);swap(w[i],w[i+1]);}}
    double cur=eval(ws); int stall=0; double temp=0.02;
    while(stall<3000&&el()<T){ auto w2=ws; int k=1+rng()%2; while(k--){auto&w=w2[rng()%m]; int r=rng()%3; if(r==0){int i=rng()%(n-1);swap(w[i],w[i+1]);} else if(r==1){int i=rng()%n,j=rng()%n; int x=w[i]; w.erase(w.begin()+i); w.insert(w.begin()+j,x);} else {int q=rng()%m; int i=rng()%n; W nw; if(q){} // copy prefix of other word
              auto&o=ws[q]; nw.assign(o.begin(),o.begin()+i); for(int x:w) if(find(nw.begin(),nw.end(),x)==nw.end()) nw.push_back(x); w=nw;}}
      double e=eval(w2); it++; if(e<=cur||exp((cur-e)/temp)>(rng()%1000000)/1e6){ if(e<cur-1e-9)stall=0; ws=w2;cur=e;} stall++; temp*=0.9995; if(temp<1e-4)temp=1e-4;
      if(cur<best-1e-9){best=cur; vector<int>L; eval(ws,&L); printf("n%d m%d best %.6f |F|=%zu:",n,m,best,L.size()); for(auto&w:ws){for(int x:w)printf("%d",x);printf(" ");} puts(""); fflush(stdout);} } }
  fprintf(stderr,"n%d m%d it %ld best %.6f\n",n,m,it,best);}
