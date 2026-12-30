// sigma-model: choose sigma: odd primes p<=2n/3 -> primes; odd m must map to multiple of all sigma(p), p|m. perfect matching?
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; mt19937 rng(1);
int n; V pr; vector<V> pf; map<int,int> sig;
vector<V> lst; V mt,mj; vector<int> vis; int st;
// aug DFS over j multiples of s
vector<int> S;
bool aug(int a){ int s=S[a]; if(s>n) return false;
 for(int j=s;j<=n;j+=s) if(!mj[j]){mj[j]=a;mt[a]=j;return true;}
 for(int j=s;j<=n;j+=s) if(vis[j]!=st){vis[j]=st; if(aug(mj[j])){mj[j]=a;mt[a]=j;return true;}}
 return false;}
int calcS(int m){ long s=1; for(int p:pf[m]) if(3*p<=2*n-1){int q=sig[p]; if(s%q) s*=q; if(s>n) return n+1;} return s;}
int run(vector<int>&un){ // rematch keeping valid; returns deficiency
 for(int m=1;m<2*n;m+=2){S[m]=calcS(m); if(mt[m]&&(S[m]>n||mt[m]%S[m])){mj[mt[m]]=0;mt[m]=0;}}
 int d=0; un.clear();
 for(int m=1;m<2*n;m+=2) if(!mt[m]){++st; if(!aug(m)){d++;un.push_back(m);}}
 return d;}
FILE*dump=0; int main(int c,char**v){ if(getenv("DUMP")) dump=fopen(getenv("DUMP"),"w");int a=atoi(v[1]),b=atoi(v[2]);double tl=atof(v[3]);int step=c>4?atoi(v[4]):1;
 int M=2*b+5; pf.assign(M,{}); for(int p=2;p<M;p++) if(pf[p].empty()){pr.push_back(p);for(int k=p;k<M;k+=p)pf[k].push_back(p);}
 for(size_t i=1;i<pr.size();i++) sig[pr[i]]= pr[i]<14?pr[i-1]:2;
 for(n=a;n<=b;n+=step){ S.assign(2*n+2,0);mt.assign(2*n+2,0);mj.assign(n+1,0);vis.assign(n+1,0);st=0;
  V un; int d=run(un),best=d; clock_t t0=clock(); long it=0; V cp; for(int p:pr) if(p>2&&3*p<=2*n-1) cp.push_back(p);
  while(d>0&&(clock()-t0)<tl*CLOCKS_PER_SEC){ it++; double el=(double)(clock()-t0)/CLOCKS_PER_SEC/tl; double T=0.7*(1-el)+0.12;
   int p; if(rng()%2){int m=un[rng()%un.size()]; V o; for(int x:pf[m]) if(3*x<=2*n-1)o.push_back(x); p=o.empty()?cp[rng()%cp.size()]:o[rng()%o.size()];} else p=cp[rng()%cp.size()];
   int q; int r=rng()%4; if(r==0) q=pr[rng()%3]; else {int hi=0; while(hi<(int)pr.size()&&pr[hi]<=min(n/2,2*p)) hi++; q=pr[rng()%hi]; }
   int p2=0,o2=0; int old=sig[p]; if(r==1){p2=cp[rng()%cp.size()];o2=sig[p2];q=o2;sig[p2]=old;}
   if(q==old) {continue;}
   auto smt=mt,smj=mj; auto sun=un; sig[p]=q; int e=run(un);
   if(e<=d||exp((d-e)/T)*4294967296.0>rng()) d=e; else {sig[p]=old; if(p2)sig[p2]=o2; mt=smt;mj=smj;un=sun;}
   best=min(best,d);}
  if(!d&&dump){fprintf(dump,"%d",n); for(int j=1;j<=n;j++) fprintf(dump," %d",mj[j]); fprintf(dump,"\n");}
  if(d>0||n%250==0||step>1){printf("n=%d %s best=%d it=%ld t=%.1f",n,d?"FAIL":"ok",best,it,(double)(clock()-t0)/CLOCKS_PER_SEC);  puts("");fflush(stdout);} }
}
