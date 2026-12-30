// Simple consequences of public graphs: delete vertices one at a time (beam), or add one vertex joined to a
// largest set of vertices pairwise at distance >=3 (exact clique with node cap), plus free edges. No rewiring search.
#include <bits/stdc++.h>
using namespace std; typedef bitset<256> B; mt19937 rng(1);
struct G{int n,m;vector<B>a;string src;};
uint64_t h(const G&g){vector<uint64_t>c(g.n,1),d(g.n);for(int t=0;t<4;t++){for(int i=0;i<g.n;i++){uint64_t s=c[i]*0x9E3779B97F4A7C15ull;for(int j=g.a[i]._Find_first();j<256;j=g.a[i]._Find_next(j)){uint64_t x=c[j]+0x1234567;x^=x>>31;x*=0xBF58476D1CE4E5B9ull;x^=x>>29;s+=x;}d[i]=s;}c=d;}uint64_t r=g.m;for(auto x:c){x^=x>>30;x*=0x94D049BB133111EBull;r+=x^(x>>27);}return r;}
G del(const G&g,int v){G r{g.n-1,g.m-(int)g.a[v].count(),{},g.src};r.a.resize(g.n-1);for(int i=0,k=0;i<g.n;i++)if(i!=v){B x;for(int j=g.a[i]._Find_first();j<256;j=g.a[i]._Find_next(j))if(j!=v)x[j-(j>v)]=1;r.a[k++]=x;}return r;}
void fe(G&g){for(int u=0;u<g.n;u++){while(1){B d=g.a[u];d[u]=1;B e=d;for(int w=0;w<g.n;w++)if(d[w])e|=g.a[w];B f=e;for(int w=0;w<g.n;w++)if(e[w])f|=g.a[w];int k=-1;for(int w=0;w<g.n;w++)if(!f[w]){k=w;break;}if(k<0)break;g.a[u][k]=1;g.a[k][u]=1;g.m++;}}}
vector<B>H;vector<int>cur;vector<vector<int>>bestS;size_t bs;long nodes;
void bk(B P){if(++nodes>400000)return;if(P.none()){if(cur.size()>bs){bs=cur.size();bestS.clear();}if(cur.size()==bs&&bestS.size()<12)bestS.push_back(cur);return;}
 vector<int>o,c;B U=P;int k=0;while(U.any()){k++;B Q=U;while(Q.any()){int v=Q._Find_first();Q[v]=0;U[v]=0;Q&=~H[v];o.push_back(v);c.push_back(k);}}
 for(int i=o.size()-1;i>=0;i--){if(cur.size()+c[i]<bs||(cur.size()+c[i]==bs&&bestS.size()>=12))return;cur.push_back(o[i]);bk(P&H[o[i]]);cur.pop_back();P[o[i]]=0;}}
vector<G> ext(const G&g){H.assign(g.n,B());B all;for(int i=0;i<g.n;i++)all[i]=1;for(int i=0;i<g.n;i++){B e=g.a[i];e[i]=1;for(int w=0;w<g.n;w++)if(g.a[i][w])e|=g.a[w];H[i]=all&~e;}bs=0;bestS.clear();cur.clear();nodes=0;bk(all);vector<G>r;for(auto&S:bestS){G x=g;x.n++;x.a.push_back(B());for(int v:S){x.a[v][g.n]=1;x.a[g.n][v]=1;}x.m+=S.size();fe(x);r.push_back(x);}return r;}
int main(int c,char**v){size_t W=atoi(v[2]),X=atoi(v[3]);rng.seed(atoi(v[4]));map<int,vector<G>>P;ifstream f(v[1]);string l;while(getline(f,l)){stringstream s(l);G g;s>>g.src>>g.n>>g.m;g.a.resize(g.n);int a,b;while(s>>a>>b)g.a[a][b]=g.a[b][a]=1;P[g.n].push_back(g);}
 map<int,set<uint64_t>>seen;auto trim=[&](int n){auto&p=P[n];shuffle(p.begin(),p.end(),rng);stable_sort(p.begin(),p.end(),[](const G&a,const G&b){return a.m>b.m;});vector<G>q;set<uint64_t>s;for(auto&g:p){if(q.size()>=W)break;if(s.insert(h(g)).second)q.push_back(g);}p=q;};
 int lo=atoi(v[6]),hi=atoi(v[7]);for(int r=0;r<2;r++){
  for(int n=lo;n<hi;n++){trim(n);vector<G>add;size_t k=0;for(auto&g:P[n]){if(k++>=X)break;for(auto&x:ext(g))add.push_back(x);}auto&q=P[n+1];q.insert(q.end(),add.begin(),add.end());}
  for(int n=hi;n>lo;n--){trim(n);auto&q=P[n-1];for(auto&g:P[n]){int md=999;for(auto&b:g.a)md=min(md,(int)b.count());for(int i=0;i<g.n;i++)if((int)g.a[i].count()<=md+(r==1&&W<400))q.push_back(del(g,i));}trim(n-1);}
  for(int n=lo;n<=hi;n++){trim(n);printf("%d %d %d %s\n",r,n,P[n].empty()?0:P[n][0].m,P[n].empty()?"-":P[n][0].src.c_str());}fflush(stdout);} if(c>5)for(int n=lo;n<=hi;n++)if(!P[n].empty()){auto&g=P[n][0];ofstream o(string(v[5])+"/n"+to_string(n)+"_e"+to_string(g.m)+".txt");for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(g.a[i][j])o<<j<<" "<<i<<"\n";}
}
