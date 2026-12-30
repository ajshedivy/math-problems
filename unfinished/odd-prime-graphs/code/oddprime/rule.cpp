#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
int n; V pr; vector<V> pf; V S,mt,mj,vis; int st;
bool aug(int a){int s=S[a]; for(int j=s;j<=n;j+=s) if(!mj[j]){mj[j]=a;mt[a]=j;return true;}
 for(int j=s;j<=n;j+=s) if(vis[j]!=st){vis[j]=st; if(aug(mj[j])){mj[j]=a;mt[a]=j;return true;}} return false;}
int rule; int prevp(int p){int i=lower_bound(pr.begin(),pr.end(),p)-pr.begin(); return pr[i-1];}
int sigma(int p){ double r=sqrt(2.0*n);
 switch(rule){
 case 1: return prevp(p);
 case 2: return p<=r? prevp(p):2;
 case 3: return p==3?2: (p<=r? prevp(p): 2);
 case 4: { // largest prime <= p/2 , 3->2 ,5->2
   if(p<=5) return 2; int q=p/2; while(!binary_search(pr.begin(),pr.end(),q)) q--; return q;}
 case 5: { if(p<=5) return 2; if(p>r) {int q=p/2; while(!binary_search(pr.begin(),pr.end(),q)) q--; return q;} return prevp(p);}
 }return 2;}
int main(int c,char**v){rule=atoi(v[1]);int a=atoi(v[2]),b=atoi(v[3]); int M=2*b+5; pf.assign(M,{});
 for(int p=2;p<M;p++) if(pf[p].empty()){pr.push_back(p);for(int k=p;k<M;k+=p)pf[k].push_back(p);}
 int fails=0;
 for(n=a;n<=b;n++){ S.assign(2*n+2,1);mt.assign(2*n+2,0);mj.assign(n+1,0);vis.assign(n+1,0);st=0; int d=0,big=0;
  for(int m=1;m<2*n;m+=2){long s=1; for(int p:pf[m]) if(3*p<=2*n-1){int q=sigma(p); if(s%q) s*=q; if(s>n){s=n+1;break;}} S[m]=s; if(s>n) big++;}
  if(big){ if(fails<10)printf("n=%d big=%d\n",n,big); fails++; continue;}
  vector<int> ord; for(int m=1;m<2*n;m+=2) ord.push_back(m); sort(ord.begin(),ord.end(),[&](int x,int y){return S[x]>S[y];});
  for(int m:ord){++st; if(!aug(m)) d++;}
  if(d){ if(fails<10) printf("n=%d def=%d\n",n,d); fails++;}
 }
 printf("rule %d range %d..%d fails %d\n",rule,a,b,fails);}
