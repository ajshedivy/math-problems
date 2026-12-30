// search NM posets (m,r1,r2,m) without nesting. graphs = supports of transportation-polytope vertices
#include <bits/stdc++.h>
using namespace std; mt19937_64 R;
struct T{int a,b;vector<vector<int>> w;}; // rows a with sum b' , cols
int gc(int a,int b){return b?gc(b,a%b):a;}
// weights: row sum = B/g, col sum = A/g for A rows, B cols
T rnd(int A,int B){T t;t.a=A;t.b=B;t.w.assign(A,vector<int>(B,0));int g=gc(A,B);vector<int> r(A,B/g),c(B,A/g);
 vector<pair<int,int>> cells;for(int i=0;i<A;i++)for(int j=0;j<B;j++)cells.push_back({i,j});shuffle(cells.begin(),cells.end(),R);
 for(auto[i,j]:cells){int x=min(r[i],c[j]);t.w[i][j]=x;r[i]-=x;c[j]-=x;} return t;}
// pivot: choose random zero cell, find cycle in support (if connected), push; else merge via two-cell swap
bool pivot(T&t){int A=t.a,B=t.b; for(int tr=0;tr<50;tr++){int i=R()%A,j=R()%B; if(t.w[i][j])continue;
  // bfs path from row i to col j in support
  vector<int> par(A+B,-2);deque<int> q;q.push_back(i);par[i]=-1;
  while(!q.empty()&&par[A+j]==-2){int u=q.front();q.pop_front(); if(u<A){for(int c=0;c<B;c++)if(t.w[u][c]&&par[A+c]==-2){par[A+c]=u;q.push_back(A+c);}} else for(int r=0;r<A;r++)if(t.w[r][u-A]&&par[r]==-2){par[r]=u;q.push_back(r);}}
  vector<pair<int,int>> minus,plus;plus.push_back({i,j});
  if(par[A+j]==-2){ // different components: pick random edge in comp of i's row and in comp of j's col
   vector<int> cs,rs;for(int c=0;c<B;c++)if(t.w[i][c])cs.push_back(c);for(int r=0;r<A;r++)if(t.w[r][j])rs.push_back(r);
   int c=cs[R()%cs.size()],r=rs[R()%rs.size()];minus={{i,c},{r,j}};plus.push_back({r,c}); if(t.w[r][c])continue;
  } else {int u=A+j;bool mi=true;while(par[u]!=-1){int p=par[u];pair<int,int> e= u<A?make_pair(u,p-A):make_pair(p,u-A);(mi?minus:plus).push_back(e);mi=!mi;u=p;}}
  int x=1e9;for(auto&e:minus)x=min(x,t.w[e.first][e.second]);for(auto&e:minus)t.w[e.first][e.second]-=x;for(auto&e:plus)t.w[e.first][e.second]+=x;return true;}
 return false;}
int m,r1,r2; T a,b,c; 
vector<vector<int>> L0adj,L1adj; vector<vector<int>> up; // L1adj: x->ys ; up: y->L3
int M[64];bool usedY[64]; long long sols,tot,cap;
int mt3[64];int owner[64]; 
// paths L0->x->(M x)->L3 , vertex cap on x: use augmenting (matroid-free) flow: unit flow; do simple DFS residual
int fx[64],xu[64],xv[64]; // fx: x used; xu[x]=L0 vertex, xv[x]=L3 vertex
int l3x[64],l0x[64]; bool vis[256];
// node ids: 0..m-1 L0, 100+x xin, 164+x xout, 0..: L3 t
bool visxin[64],visxout[64],visv[64];
bool dfsOut(int x);
bool dfsIn(int x);
bool dfsU(int u){for(int x:L0adj[u])if(l0x[u]!=x&&!visxin[x]&&dfsIn(x)){l0x[u]=x;xu[x]=u;return true;}return false;}
bool dfsV(int v){if(visv[v])return false;visv[v]=true; if(l3x[v]<0)return true; int x=l3x[v]; // residual: v->xout of x
  if(!visxout[x]){visxout[x]=true; // xout can go to other v' or back through xin (if used)
   for(int w:up[M[x]])if(w!=v&&dfsV(w)){l3x[w]=x;xv[x]=w;return true;}
   // cancel flow through x: xout->xin -> back to its L0 vertex
   if(xu[x]>=0&&!visxin[x]){visxin[x]=true;int u=xu[x];int old=l0x[u]; 
     for(int y:L0adj[u])if(y!=x&&!visxin[y]&&dfsIn(y)){l0x[u]=y;xu[y]=u;xu[x]=-1;xv[x]=-1;return true;} (void)old;}
  } return false;}
bool dfsIn(int x){if(visxin[x])return false;visxin[x]=true; if(xu[x]<0){ if(visxout[x])return false;visxout[x]=true; for(int w:up[M[x]])if(dfsV(w)){l3x[w]=x;xv[x]=w;return true;} return false;}
  int u=xu[x]; for(int y:L0adj[u])if(y!=x&&!visxin[y]&&dfsIn(y)){l0x[u]=y;xu[y]=u;return true;} return false;}
bool full(){fill(xu,xu+r1,-1);fill(xv,xv+r1,-1);fill(l3x,l3x+m,-1);fill(l0x,l0x+m,-1);
 for(int u=0;u<m;u++){memset(visxin,0,sizeof visxin);memset(visxout,0,sizeof visxout);memset(visv,0,sizeof visv);if(!dfsU(u))return false;}
 return true;}
vector<int> ordx;
void rec(int i){ if(sols>=cap)return; if(i==r1){tot++;if(full())sols++;return;} int x=ordx[i];
 for(int y:L1adj[x])if(!usedY[y]){usedY[y]=1;M[x]=y;rec(i+1);usedY[y]=0;}}
long long eval(long long cp){L0adj.assign(m,{});L1adj.assign(r1,{});up.assign(r2,{});
 for(int i=0;i<m;i++)for(int j=0;j<r1;j++)if(a.w[i][j])L0adj[i].push_back(j);
 for(int i=0;i<r1;i++)for(int j=0;j<r2;j++)if(b.w[i][j])L1adj[i].push_back(j);
 for(int i=0;i<r2;i++)for(int j=0;j<m;j++)if(c.w[i][j])up[i].push_back(j);
 ordx.resize(r1);iota(ordx.begin(),ordx.end(),0);sort(ordx.begin(),ordx.end(),[&](int p,int q){return L1adj[p].size()<L1adj[q].size();});
 sols=tot=0;cap=cp;memset(usedY,0,sizeof usedY);rec(0);return sols;}
int main(int n,char**v){m=atoi(v[1]);r1=atoi(v[2]);r2=atoi(v[3]);double secs=atof(v[4]);R.seed(n>5?atoi(v[5]):1);
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 long long gbest=1e18;long long it=0;int rs=0;
 while(el()<secs){rs++;a=rnd(m,r1);b=rnd(r1,r2);c=rnd(r2,m);long long cur=eval(1e7);double Tm=0.3;int stale=0;
  while(el()<secs&&stale<3000){it++;T sa=a,sb=b,sc=c;int k=R()%3;pivot(k==0?a:k==1?b:c);if(R()%3==0)pivot(R()%2?a:c);
   long long lim=(long long)((cur+1)*3);long long e=eval(lim);
   double d=log(e+1.)-log(cur+1.); if(d<=0||exp(-d/Tm)>(R()%1000000)/1e6){if(e<cur)stale=0;else stale++;cur=e;}else{a=sa;b=sb;c=sc;stale++;}
   if(cur<gbest){gbest=cur;}
   if(cur==0){eval(1e18);printf("COUNTEREXAMPLE %d %d %d matchings=%lld\n",m,r1,r2,tot);
     for(auto*t:{&a,&b,&c}){for(auto&row:t->w){for(int x:row)printf("%d ",x);puts("");}puts("--");}return 0;}
   Tm=max(0.05,Tm*0.9995);} }
 printf("%d %d %d best=%lld iters=%lld restarts=%d\n",m,r1,r2,gbest,it,rs);}
