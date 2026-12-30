// independent test. modes: rand n count seed ; spec k count seed ; edge n count seed
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; typedef vector<u> G; mt19937_64 rng;
int n; 
bool okH(const G&g){for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!(g[i]>>j&1)&&__builtin_popcount(g[i])+__builtin_popcount(g[j])<n-2)return false;return true;}
u comp(const G&g,int s){u c=1u<<s,f=c;while(f){int v=__builtin_ctz(f);f&=f-1;u w=g[v]&~c;c|=w;f|=w;}return c;}
bool conn(const G&g){return comp(g,0)==(1u<<n)-1;}
// reachable sets: existence of odd tree on set; dfs w/ memo from starts
static vector<char> seen; 
bool ostFrom(const G&g,vector<u> st){u full=(1u<<n)-1;fill(seen.begin(),seen.end(),0);for(u s:st)seen[s]=1;
 while(!st.empty()){u S=st.back();st.pop_back();if(S==full)return true;
  for(u t=S;t;t&=t-1){int v=__builtin_ctz(t);u o=g[v]&~S;for(u a=o;a;a&=a-1){u p=a&-a;for(u b=a&(a-1);b;b&=b-1){u T=S|p|(b&-b);if(!seen[T]){seen[T]=1;st.push_back(T);}}}}}
 return false;}
bool ost(const G&g){vector<u> st;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g[i]>>j&1)st.push_back(1u<<i|1u<<j);return ostFrom(g,st);}
int type(const G&g){ // 1 even bip,2 even bridge
 vector<int>c(n,-1);c[0]=0;vector<int>q{0};bool bip=true;for(size_t h=0;h<q.size();h++){int v=q[h];for(int w=0;w<n;w++)if(g[v]>>w&1){if(c[w]<0){c[w]=1-c[v];q.push_back(w);}else if(c[w]==c[v])bip=false;}}
 if(bip&&count(c.begin(),c.end(),0)%2==0)return 1;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g[i]>>j&1){G h=g;h[i]^=1u<<j;h[j]^=1u<<i;u C=comp(h,i);if(!(C>>j&1)&&__builtin_popcount(C)%2==0)return 2;}
 return 0;}
void pr(const G&g){for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g[i]>>j&1)printf("%d-%d ",i,j);puts("");}
void del(G&g,int i,int j){g[i]&=~(1u<<j);g[j]&=~(1u<<i);} void add(G&g,int i,int j){if(i!=j){g[i]|=1u<<j;g[j]|=1u<<i;}}
G seed(int kind){G g(n,0);double p=(rng()%60+40)/100.;auto R=[&](double q){return (rng()%1000)<q*1000;};
 int a=1+rng()%(n-1); double lo=(rng()%30)/100.;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){bool s=(i<a)==(j<a);double q=kind==0?p:kind==1?(s?lo:1):kind==2?(s?1:lo):(s?p:lo*2);if(R(q))add(g,i,j);}
 return g;}
void minimise(G&g,int keep){vector<pair<int,int>>e;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g[i]>>j&1)e.push_back({i,j});shuffle(e.begin(),e.end(),rng);
 for(auto[i,j]:e){if((int)(rng()%100)<keep)continue;del(g,i,j);if(!conn(g)||!okH(g))add(g,i,j);}}
bool allTri(const G&g){for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if((g[i]>>j&1)&&!(g[i]&g[j]))return false;return true;}
int main(int c,char**v){string m=v[1];int k=atoi(v[2]);long N=atol(v[3]);rng.seed(atol(v[4]));long tot=0,no=0,t1=0,t2=0,tri=0,bad=0;
 if(m=="rand"){n=k;seen.resize(1u<<n);while(tot<N){G g=seed(rng()%4);
   // repair to satisfy H: add random missing edges
   while(!conn(g)||!okH(g)){int i=rng()%n,j=rng()%n;add(g,i,j);} minimise(g,(rng()%3)*10);
   tot++;bool o=ost(g);int t=type(g);if(allTri(g)){tri++;if(!o){bad++;pr(g);}} if(!o)no++;t1+=t==1;t2+=t==2;if(o!=(t==0)){bad++;pr(g);}}}
 if(m=="tri"){n=k;seen.resize(1u<<n);while(tot<N){G g=seed(rng()%4);while(!conn(g)||!okH(g)||!allTri(g)){int i=rng()%n,j=rng()%n;add(g,i,j);}
   vector<pair<int,int>>e;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g[i]>>j&1)e.push_back({i,j});shuffle(e.begin(),e.end(),rng);
   for(auto[i,j]:e){del(g,i,j);if(!conn(g)||!okH(g)||!allTri(g))add(g,i,j);}
   tot++;if(!ost(g)){bad++;pr(g);}}}
 if(m=="spec"){ // x=0,y=1,X=2..k+1,Y=k+2..2k+1,z,z'
   n=2*k+4;seen.resize(1u<<n);while(tot<N){G g(n,0);add(g,0,1);for(int i=0;i<k;i++){add(g,0,2+i);add(g,1,2+k+i);}
    double pi=(rng()%100)/100.,pc=(rng()%100)/100.,pz=(rng()%100)/100.;bool part=rng()%2;int zz=2*k+2;
    for(int i=2;i<n;i++)for(int j=i+1;j<n;j++){double q; if(j>=zz){ if(i>=zz)q=rng()%2; else q=part?(((i<2+k)==(j==zz))?0.95:0.05):pz;} else q=((i<2+k)==(j<2+k))?pi:pc; if(rng()%1000<q*1000)add(g,i,j);}
    int guard=0;while(!okH(g)&&guard<5000){int i=2+rng()%(n-2),j=2+rng()%(n-2);add(g,i,j);guard++;} if(!okH(g)||!conn(g))continue;
    vector<pair<int,int>>e;for(int i=2;i<n;i++)for(int j=i+1;j<n;j++)if(g[i]>>j&1)e.push_back({i,j});shuffle(e.begin(),e.end(),rng);
    for(auto[i,j]:e){del(g,i,j);if(!okH(g)||!conn(g))add(g,i,j);}
    tot++;bool o=ost(g);int t=type(g);if(!o)no++;t1+=t==1;t2+=t==2;if(!o&&t!=1){bad++;pr(g);} }}
 if(m=="edge"){n=k;seen.resize(1u<<n);while(tot<N){G g=seed(rng()%4);auto ok=[&]{for(int i=0;i<n;i++)if(__builtin_popcount(g[i])<n/2)return false;return true;};
    while(!ok())add(g,rng()%n,rng()%n);vector<pair<int,int>>e;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g[i]>>j&1)e.push_back({i,j});shuffle(e.begin(),e.end(),rng);
    int keep=(rng()%3)*4;for(auto[i,j]:e){if((int)(rng()%100)<keep)continue;del(g,i,j);if(!ok())add(g,i,j);} tot++;
    auto bipK=[&](G h){u A=~h[0]&((1u<<n)-1);if(__builtin_popcount(A)!=n/2)return false;u B=((1u<<n)-1)^A;for(int i=0;i<n;i++)if(h[i]!=((A>>i&1)?B:A))return false;return true;};
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g[i]>>j&1){bool o=ostFrom(g,{1u<<i|1u<<j});G h=g;del(h,i,j);bool ex=(n%4==0&&bipK(g))||(n%4==2&&bipK(h));if(!o)no++;t1+=ex;if(o==ex){bad++;pr(g);}}}}
 if(m=="g6"){n=k;seen.resize(1u<<n);string l;while(getline(cin,l)){G g(n,0);int b=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,b++)if((l[1+b/6]-63)>>(5-b%6)&1)add(g,i,j);if(!okH(g))continue;tot++;bool o=ost(g);int t=type(g);if(!o)no++;t1+=t==1;t2+=t==2;if(allTri(g)){tri++;if(!o){puts("TRI");}}if(o!=(t==0)){bad++;printf("%s ",l.c_str());pr(g);}}}
 printf("%s %d tot=%ld noOST=%ld bip/exc=%ld bridge=%ld tri=%ld BAD=%ld\n",m.c_str(),k,tot,no,t1,t2,tri,bad);}
