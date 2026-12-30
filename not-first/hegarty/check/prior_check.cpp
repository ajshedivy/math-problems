// Independent re-implementation, from the text of iis:2612.01529 Section 4, of its finite check.
// usage: prior_check b0 b1 M0 M1
#include <bits/stdc++.h>
using namespace std; typedef long long ll; int b; ll f(ll x){return x-x/b;}
ll X,D,e,c; ll viol=0,sets=0; vector<int> B; vector<char> in; vector<char> badz; vector<ll> ub;
bool okadd(int v){ // B together with v free of x+by=b^2z ; v smaller than all in B
  in[v]=1; bool ok=true; auto has=[&](ll t){return t>=1&&t<=X&&in[t];};
  if(ok) for(ll y=1;y<=X&&ok;y++) if(in[y]){ // v as z, v as x, v as y
     if(has((ll)b*b*v-b*y)) ok=false;
     ll k=v+b*y; if(k%(b*b)==0&&has(k/(b*b))) ok=false;
     if(has((ll)b*b*y-b*v)) ok=false; }
  if(!ok) in[v]=0; return ok;}
void leaf(){ if((ll)B.size()<=c) return; sets++; set<ll> R; for(int z:B)for(int y:B) if(y%b){ll j=(ll)b*z-y; if(j>e&&j<=D)R.insert(j);}
  if((ll)B.size()>c+(ll)R.size()) viol++; }
void dfs(ll v){ if((ll)B.size()+ub[v]<=c) return; if(v==0){leaf();return;}
  if(v%((ll)b*b*b)&&!badz[v]&&okadd(v)){B.push_back(v);dfs(v-1);B.pop_back();in[v]=0;} dfs(v-1);}
int main(int a,char**g){int b0=atoi(g[1]),b1=atoi(g[2]),M0=atoi(g[3]),M1=atoi(g[4]); ll tri=0,quad=0,ch=0,fin=0;
 for(b=b0;b<=b1;b++)for(ll M=M0;M<=M1;M++)for(ll N=b*M;N<b*M+b;N++){tri++;for(ll h=0;h<=M;h++){quad++;
  ll T=f(M/b); D=max(M,min(N,b*(h+1)-1)); ll C=T+f(N+h)-f(D); ll Cp=M>=b?C-1:C; ll top=(2*N+M)/b;
  if(f(top)<=Cp) continue;
  for(X=max(1LL,Cp+1);X<=top;X++){ch++; e=max(M,min(D,b*X-N-h-1)); c=Cp+f(e)-f(M); if(f(X)<=c)continue;
   badz.assign(X+1,0); // z excluded directly by (5): X - units(I_z) <= c
   for(ll z=1;z<=X;z++){ll lo=max(1LL,b*z-D),hi=min(X,b*z-e-1); ll u=hi>=lo?f(hi)-f(lo-1):0; if(X-u<=c)badz[z]=1;}
   if(badz[X])continue; ub.assign(X+1,0); for(ll t=1;t<=X;t++) ub[t]=min(f(t),ub[t-1]+(badz[t]?0:1)); if(ub[X]<=c)continue;
   in.assign(X+1,0);B.clear(); fin++; if(X%((ll)b*b*b)&&okadd(X)){B.push_back(X);dfs(X-1);} }}}
 printf("b %d-%d M %d-%d: triples %lld quadruples %lld choices %lld searched %lld sets %lld VIOLATIONS %lld\n",b0,b1,M0,M1,tri,quad,ch,fin,sets,viol);}
