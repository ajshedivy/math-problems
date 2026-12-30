// Orbit annealer for covering designs: solution = set of block orbits under prescribed group G.
// E = blocks/|G| + mu * uncovered_tsets/|G| ; variable number of orbits.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned char u8;
typedef unsigned __int128 u128;
static u64 S[4]; static inline u64 rotl(u64 x,int k){return x<<k|x>>(64-k);}
static inline u64 rnd(){u64 r=rotl(S[1]*5,7)*9,t=S[1]<<17;S[2]^=S[0];S[3]^=S[1];S[1]^=S[2];S[0]^=S[3];S[2]^=t;S[3]=rotl(S[3],45);return r;}
static inline unsigned ri(unsigned n){return (unsigned)(((rnd()>>32)*n)>>32);}
static inline double rd(){return (rnd()>>11)*0x1.0p-53;}
static void seed(u64 s){for(int i=0;i<4;i++){s+=0x9e3779b97f4a7c15ULL;u64 z=s;z=(z^z>>30)*0xbf58476d1ce4e5b9ULL;z=(z^z>>27)*0x94d049bb133111ebULL;S[i]=z^z>>31;}}
int v,k,t; unsigned B[100][9]; // B[n][r]=C(n,r)
typedef array<u8,64> Perm;
vector<Perm> G; vector<int> orb; vector<int> osz; int NO;
static int gcd_(int a,int b){return b?gcd_(b,a%b):a;}
bool closure(vector<Perm>&gen,size_t maxo){ set<Perm> s; Perm id; id.fill(0); for(int i=0;i<v;i++)id[i]=i; G.clear();G.push_back(id);s.insert(id);
  for(size_t i=0;i<G.size();i++)for(auto&g:gen){Perm q;q.fill(0);for(int j=0;j<v;j++)q[j]=g[G[i][j]]; if(s.insert(q).second){G.push_back(q);if(G.size()>maxo)return false;}} return true;}
// random group: m copies of Z_n (or Z_p^e translations) + f fixed; multipliers with copy permutations
string desc;
bool affgroup(vector<Perm>&gen,double lo,double hi){ // m copies of F_p^e, translations + random GL elements + copy perms, f fixed
  gen.clear(); static const int PE[][2]={{2,2},{2,3},{2,4},{2,5},{2,6},{3,2},{3,3},{5,2},{7,2}}; vector<array<int,4>> op; for(int f=0;f<=4;f++)for(auto&x:PE){int q=1;for(int i=0;i<x[1];i++)q*=x[0];if((v-f)>=q&&(v-f)%q==0)op.push_back({x[0],x[1],q,f});}
  if(op.empty())return false; auto o=op[ri(op.size())];int p=o[0],e=o[1],q=o[2],f=o[3],m=(v-f)/q; desc="AGL p"+to_string(p)+"e"+to_string(e)+" m"+to_string(m)+" f"+to_string(f);
  Perm id;id.fill(0);for(int i=0;i<v;i++)id[i]=i; int pw=1; int trans=e; for(int i=0;i<trans;i++){Perm g=id;for(int c=0;c<m;c++)for(int x=0;x<q;x++){int d=x/pw%p;g[c*q+x]=c*q+x-d*pw+(d+1)%p*pw;}gen.push_back(g);pw*=p;}
  int ne=1+ri(2); for(int z=0;z<ne;z++){ vector<vector<int>> M(e,vector<int>(e)); vector<int> im(q); while(1){for(auto&r:M)for(int&x:r)x=ri(p); set<int> s; for(int x=0;x<q;x++){int y=0,pp=1,xx=x;vector<int>d(e);for(int i=0;i<e;i++){d[i]=xx%p;xx/=p;}for(int i=0;i<e;i++){int a=0;for(int j=0;j<e;j++)a+=M[i][j]*d[j];y+=a%p*pp;pp*=p;}im[x]=y;s.insert(y);}if((int)s.size()==q)break;}
    // sometimes replace by a power to get smaller order
    int pwr=1+ri(4); vector<int> r(q);iota(r.begin(),r.end(),0);for(int a=0;a<pwr;a++)for(int x=0;x<q;x++)r[x]=im[r[x]];
    vector<int> pi(m);iota(pi.begin(),pi.end(),0);if(ri(2)){int s=1+ri(m);for(int c=0;c<m;c++)pi[c]=(c+s)%m;} Perm g=id;for(int c=0;c<m;c++)for(int x=0;x<q;x++)g[c*q+x]=pi[c]*q+r[x]; if(f>=2&&ri(4)==0){int pq=1+ri(f);for(int i=0;i<pq;i++)g[m*q+i]=m*q+(i+1)%pq;} gen.push_back(g);}
  if(!closure(gen,(size_t)hi))return false;return G.size()>=lo;}
bool pglgroup(vector<Perm>&gen,double lo,double hi){ // copies of PG(1,p)
  gen.clear(); static const int P[]={5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61}; vector<array<int,3>> op;for(int f=0;f<=4;f++)for(int p:P)if((v-f)>=p+1&&(v-f)%(p+1)==0)op.push_back({p,f,(v-f)/(p+1)}); if(op.empty())return false;auto o=op[ri(op.size())];int p=o[0],f=o[1],m=o[2];desc="PGL2 p"+to_string(p)+" m"+to_string(m)+" f"+to_string(f);
  Perm id;id.fill(0);for(int i=0;i<v;i++)id[i]=i; auto inv=[&](int a){for(int b=1;b<p;b++)if(a*b%p==1)return b;return 0;};
  int ne=1+ri(2)+(ri(2)); for(int z=0;z<ne;z++){int a,b,c,d;do{a=ri(p);b=ri(p);c=ri(p);d=ri(p);}while((a*d-b*c)%p==0); vector<int> im(p+1); for(int x=0;x<=p;x++){int n,dn;if(x==p){n=a;dn=c;}else{n=(a*x+b)%p;dn=(c*x+d)%p;}im[x]=dn==0?p:n*inv(dn)%p;} int pw=1+ri(6);vector<int> r(p+1);iota(r.begin(),r.end(),0);for(int i=0;i<pw;i++)for(int x=0;x<=p;x++)r[x]=im[r[x]];
    int s=ri(m);Perm g=id;for(int cc=0;cc<m;cc++)for(int x=0;x<=p;x++)g[cc*(p+1)+x]=((cc+s)%m)*(p+1)+r[x];gen.push_back(g);}
  if(!closure(gen,(size_t)hi))return false;return G.size()>=lo;}

static u64 CURGS=0;
bool mixgroup(vector<Perm>&gen,double lo,double hi){ // one abelian group A acting on quotients A/K of several sizes, plus automorphisms
  gen.clear(); Perm id;id.fill(0);for(int i=0;i<v;i++)id[i]=i;
  bool F2=CURGS>=5000000000000000000ULL; if(!F2&&ri(3)){ // A = Z_a x Z_b, orbits Z_{a/d} x Z_{b/e}
    int a,b=1; do{a=3+ri(v-2);}while(a>v); if(ri(2)){static const int bs[]={2,3,4,5,6,7};b=bs[ri(6)];a=2+ri(max(1,v/b-1));} if(a*b>v)return false;
    vector<int> da,db;for(int d=1;d<=a;d++)if(a%d==0)da.push_back(a/d);for(int d=1;d<=b;d++)if(b%d==0)db.push_back(b/d);
    vector<array<int,3>> O;int used=0;O.push_back({0,a,b});used=a*b;int fx=0,tr=0;
    while(used<v&&tr++<60){int x=ri(2)?a:da[ri(da.size())],y=ri(2)?b:db[ri(db.size())];if(x*y==1){if(fx>=4||v-used>4)continue;fx++;}if(used+x*y>v)continue;if(v-used>4&&x*y<3)continue;O.push_back({used,x,y});used+=x*y;} if(used<v)return false; if(O.size()>11)return false;
    desc="MIX a"+to_string(a)+"b"+to_string(b)+" [";for(auto&o:O)desc+=to_string(o[1]*o[2])+" ";desc+="]";
    Perm g=id;for(auto&o:O)for(int x=0;x<o[1];x++)for(int y=0;y<o[2];y++)g[o[0]+x*o[2]+y]=o[0]+(x+1)%o[1]*o[2]+y;gen.push_back(g);
    if(b>1){g=id;for(auto&o:O)for(int x=0;x<o[1];x++)for(int y=0;y<o[2];y++)g[o[0]+x*o[2]+y]=o[0]+x*o[2]+(y+1)%o[2];gen.push_back(g);}
    int ne=ri(3);for(int z=0;z<ne;z++){int h,l=1;do h=1+ri(max(1,a-1));while(gcd_(h,a)!=1);if(b>1)do l=1+ri(b-1);while(gcd_(l,b)!=1);
      vector<int> pi(O.size());iota(pi.begin(),pi.end(),0);if(ri(2)){for(int q=0;q<6;q++){int i=ri(O.size()),j=ri(O.size());if(O[i][1]==O[j][1]&&O[i][2]==O[j][2])swap(pi[i],pi[j]);}}
      bool sh=ri(3)==0;g=id;for(size_t i=0;i<O.size();i++){auto&o=O[i];auto&r=O[pi[i]];int sx=sh?ri(o[1]):0,sy=sh?ri(o[2]):0;for(int x=0;x<o[1];x++)for(int y=0;y<o[2];y++)g[o[0]+x*o[2]+y]=r[0]+(h*x+sx)%o[1]*o[2]+(l*y+sy)%o[2];}gen.push_back(g);}
  } else { // A = F_p^e with invariant subspace; orbits p^e or p^j
    static const int PE[][2]={{2,3},{2,4},{2,5},{3,2},{3,3},{2,2}};auto&pe=PE[F2?(ri(3)?1:ri(2)?0:2):ri(6)];int p=pe[0],e=pe[1],j=1+ri(e-1),Q=1,q=1;for(int i=0;i<e;i++)Q*=p;for(int i=0;i<j;i++)q*=p;if(Q>v)return false;
    vector<array<int,2>> O;int used=0;O.push_back({0,Q});used=Q;int tr=0,fx=0;while(used<v&&tr++<60){int s=ri(2)?Q:ri(2)?q:1;if(used+s>v)continue;if(s==1){if(fx>=4||v-used>4)continue;fx++;}O.push_back({used,s});used+=s;}if(used<v||O.size()>14)return false;
    desc="MIXF p"+to_string(p)+"e"+to_string(e)+" [";for(auto&o:O)desc+=to_string(o[1])+" ";desc+="]"; int pw=1;for(int i=0;i<e;i++){Perm g=id;for(auto&o:O){if(o[1]<=pw)continue;for(int x=0;x<o[1];x++){int d=x/pw%p;g[o[0]+x]=o[0]+x-d*pw+(d+1)%p*pw;}}gen.push_back(g);pw*=p;}
    int ne=1+ri(2);for(int z=0;z<ne;z++){ // digits 0..j-1 closed under M
      vector<vector<int>>M(e,vector<int>(e));vector<int>im(Q);while(1){for(int r=0;r<e;r++)for(int c=0;c<e;c++)M[r][c]=(r<j&&c>=j)?0:ri(p);set<int>s;for(int x=0;x<Q;x++){vector<int>d(e);int xx=x;for(int i=0;i<e;i++){d[i]=xx%p;xx/=p;}int y=0,pp=1;for(int r=0;r<e;r++){int a=0;for(int c=0;c<e;c++)a+=M[r][c]*d[c];y+=a%p*pp;pp*=p;}im[x]=y;s.insert(y);}if((int)s.size()==Q)break;}
      vector<int> pi(O.size());iota(pi.begin(),pi.end(),0);if(ri(2))for(int k_=0;k_<6;k_++){int i=ri(O.size()),l=ri(O.size());if(O[i][1]==O[l][1])swap(pi[i],pi[l]);}
      Perm g=id;for(size_t i=0;i<O.size();i++)for(int x=0;x<O[i][1];x++)g[O[i][0]+x]=O[pi[i]][0]+(O[i][1]==1?0:im[x]%O[i][1]);gen.push_back(g);}
  }
  if(!closure(gen,(size_t)hi))return false;return G.size()>=lo;}
bool randgroup0(vector<Perm>&gen,double lo,double hi);

bool tdgroup(vector<Perm>&gen,double lo,double hi){ // V=F_q^d acting on s hyperplane-quotients of size q, plus f fixed points
  gen.clear();Perm id;id.fill(0);for(int i=0;i<v;i++)id[i]=i; static const int QS[]={3,4,5,7,8,9,11,13,16}; int q,d=ri(4)?2:3,s,f; vector<array<int,2>> op;
  for(int z:QS)for(int g=0;g<=4;g++)if((v-g)%z==0&&(v-g)/z>=2)op.push_back({z,g}); if(getenv("QQ")){vector<array<int,2>> o2;for(auto&z:op)if(z[0]==atoi(getenv("QQ")))o2.push_back(z);op=o2;} if(op.empty())return false; auto o=op[ri(op.size())];q=o[0];f=o[1];s=(v-f)/q; if(d==3&&q>5)d=2;
  int p=q,e=1;for(int a:{2,3})if(q%a==0){p=a;e=0;int x=q;while(x>1){x/=a;e++;}} int poly=q==4?7:q==8?11:q==16?19:0; // q=9: i^2=-1... use x^2=x+1 over F3
  auto add=[&](int a,int b){int r=0,w=1;while(a||b){r+=(a%p+b%p)%p*w;a/=p;b/=p;w*=p;}return r;};
  auto mul=[&](int a,int b){if(e==1)return a*b%p;if(p==2){int r=0;for(int i=0;i<e;i++)if(b>>i&1)r^=a<<i;for(int i=2*e;i>=e;i--)if(r>>i&1)r^=poly<<(i-e);return r;}int a0=a%3,a1=a/3,b0=b%3,b1=b/3;int c=a1*b1;return (a0*b0+c)%3+3*((a0*b1+a1*b0+c)%3);};
  auto inv=[&](int a){for(int b=1;b<q;b++)if(mul(a,b)==1)return b;return 0;};
  typedef array<int,3> V3; auto norm=[&](V3 a){int c=0;for(int i=0;i<d;i++)if(a[i]){c=a[i];break;}int k_=inv(c);V3 r{};for(int i=0;i<d;i++)r[i]=mul(a[i],k_);return make_pair(r,c);};
  vector<V3> all; {int T=1;for(int i=0;i<d;i++)T*=q;for(int x=1;x<T;x++){V3 a{};int y=x;for(int i=0;i<d;i++){a[i]=y%q;y/=q;}if(norm(a).first==a)all.push_back(a);}} if((int)all.size()<s)return false;
  int A[3][3];bool useA=ri(3)>0,fro=e>1&&ri(2); auto app=[&](V3 a){V3 r{};for(int j=0;j<d;j++)for(int i=0;i<d;i++)r[j]=add(r[j],mul(a[i],A[i][j]));if(fro){for(int j=0;j<d;j++){int z=r[j],w=z;for(int t_=1;t_<p;t_++)w=mul(w,z);r[j]=w;}}return r;};
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)A[i][j]=i==j; if(useA){for(int i=0;i<d;i++)for(int j=0;j<d;j++)A[i][j]=ri(q);}
  map<V3,int> ix;vector<V3> ch; { // choose union of orbits
    map<V3,V3> nx;set<V3> img;for(auto&a:all){V3 b=app(a);bool z=true;for(int i=0;i<d;i++)if(b[i])z=false;if(z)return false;nx[a]=norm(b).first;img.insert(nx[a]);}if(img.size()!=all.size())return false;
    vector<vector<V3>> ob;set<V3> dn;for(auto&a:all)if(!dn.count(a)){vector<V3> c;V3 x=a;while(!dn.count(x)){dn.insert(x);c.push_back(x);x=nx[x];}ob.push_back(c);}
    bool okk=false;for(int tr=0;tr<30&&!okk;tr++){for(int i=ob.size()-1;i>0;i--)swap(ob[i],ob[ri(i+1)]);ch.clear();for(auto&c:ob)if(ch.size()+c.size()<=(size_t)s)for(auto&x:c)ch.push_back(x);okk=(int)ch.size()==s;} if(!okk)return false;
  } for(int i=0;i<s;i++)ix[ch[i]]=i;
  desc="TD q"+to_string(q)+" d"+to_string(d)+" s"+to_string(s)+" f"+to_string(f)+(useA?" A":"")+(fro?" fr":"");
  for(int i=0;i<d;i++)for(int w=1;w<q;w*=p){Perm g=id;for(int c=0;c<s;c++)for(int y=0;y<q;y++)g[c*q+y]=c*q+add(y,mul(ch[c][i],w));gen.push_back(g);}
  if(ri(5)){int c0=2+ri(max(1,q-2));if(c0<q){Perm g=id;for(int c=0;c<s;c++)for(int y=0;y<q;y++)g[c*q+y]=c*q+mul(y,c0);gen.push_back(g);}}
  if(useA||fro){Perm g=id;bool good=true;for(int c=0;c<s&&good;c++){auto n=norm(app(ch[c]));auto it=ix.find(n.first);if(it==ix.end()){good=false;break;}int k_=inv(n.second);for(int y=0;y<q;y++){int z=y;if(fro){int w=z;for(int t_=1;t_<p;t_++)w=mul(w,z);z=w;}g[c*q+y]=it->second*q+mul(z,k_);}} if(!good)return false;gen.push_back(g);}
  if(f>=2&&ri(3)==0){Perm g=id;for(int i=0;i<f;i++)g[s*q+i]=s*q+(i+1)%f;gen.push_back(g);}
  if(!closure(gen,(size_t)hi))return false;return G.size()>=lo;}
bool randgroup(vector<Perm>&gen,double lo,double hi){if(CURGS>=6000000000000000000ULL)return tdgroup(gen,lo,hi);if(CURGS>=5000000000000000000ULL||(CURGS>=4000000000000000000ULL&&ri(10)<8))return mixgroup(gen,lo,hi);int r=ri(10);if(r<3)return affgroup(gen,lo,hi);if(r<4)return pglgroup(gen,lo,hi);return randgroup0(gen,lo,hi);}
bool randgroup0(vector<Perm>&gen,double lo,double hi){
  gen.clear(); int f=ri(4)==0?ri(5):ri(3); int w=v-f; vector<int> ds; for(int d=3;d<=w;d++)if(w%d==0)ds.push_back(d); int n=ds[ri(ds.size())],m=w/n; if(m>9)return false;
  Perm id;id.fill(0);for(int i=0;i<v;i++)id[i]=i; desc="f"+to_string(f)+" n"+to_string(n)+" m"+to_string(m);
  // additive structure: factor n as a*b optionally
  int a=n,b=1; vector<int> fs; for(int d=2;d*d<=n;d++)if(n%d==0)fs.push_back(d); if(fs.size()&&ri(2)){b=fs[ri(fs.size())];a=n/b;}
  auto ix=[&](int c,int x,int y){return c*n+x*b+y;};
  Perm g=id; for(int c=0;c<m;c++)for(int x=0;x<a;x++)for(int y=0;y<b;y++)g[ix(c,x,y)]=ix(c,(x+1)%a,y); gen.push_back(g);
  if(b>1){g=id;for(int c=0;c<m;c++)for(int x=0;x<a;x++)for(int y=0;y<b;y++)g[ix(c,x,y)]=ix(c,x,(y+1)%b);gen.push_back(g);} desc+=" a"+to_string(a)+"b"+to_string(b);
  int ne=ri(3)+(m==1); for(int e=0;e<ne;e++){ // affine-ish generator: (c,(x,y)) -> (pi c, M(x,y)+s_c)
    int M[4]={1,0,0,1}; if(ri(4)){ if(a==b){ do{for(int i=0;i<4;i++)M[i]=ri(a);}while(gcd_(((M[0]*M[3]-M[1]*M[2])%a+a)%a,a)!=1);} else {do M[0]=1+ri(a-1);while(gcd_(M[0],a)!=1); if(b>1){do M[3]=1+ri(b-1);while(gcd_(M[3],b)!=1);} } }
    vector<int> pi(m);iota(pi.begin(),pi.end(),0); int ty=ri(3); if(ty==1){int r=1+ri(m);for(int c=0;c<m;c++)pi[c]=(c+r)%m;} else if(ty==2){for(int i=m-1;i>0;i--)swap(pi[i],pi[ri(i+1)]);}
    int sh=ri(3)==0; g=id; for(int c=0;c<m;c++){int sx=sh?ri(a):0,sy=sh?ri(b):0;for(int x=0;x<a;x++)for(int y=0;y<b;y++)g[ix(c,x,y)]=ix(pi[c],(M[0]*x+M[1]*y+sx)%a,(M[2]*x+M[3]*y+sy)%b);}
    if(f>=2&&ri(4)==0){int p=1+ri(f);for(int i=0;i<p;i++)g[w+i]=w+(i+1)%p;}
    gen.push_back(g);}
  if(!closure(gen,(size_t)hi))return false; return G.size()>=lo;
}
inline unsigned rk(const u8*s){unsigned r=0;for(int i=0;i<t;i++)r+=B[s[i]][i+1];return r;}
void orbits(vector<Perm>&gen){ unsigned N=B[v][t]; orb.assign(N,-1);osz.clear();NO=0; vector<unsigned> st; u8 s[8],q[8];
  auto unrank=[&](unsigned r,u8*s){int n=v-1;for(int i=t;i>=1;i--){while(B[n][i]>r)n--;s[i-1]=n;r-=B[n][i];n--;}};
  for(unsigned r=0;r<N;r++)if(orb[r]<0){int c=0;orb[r]=NO;st.push_back(r);while(st.size()){unsigned x=st.back();st.pop_back();c++;unrank(x,s);for(auto&g:gen){for(int i=0;i<t;i++){u8 y=g[s[i]];int j=i;while(j>0&&q[j-1]>y){q[j]=q[j-1];j--;}q[j]=y;}unsigned z=rk(q);if(orb[z]<0){orb[z]=NO;st.push_back(z);}}}osz.push_back(c);NO++;}}

vector<unsigned long long> BK[65]; 
int main(int argc,char**argv){int WS=getenv("WS")?atoi(getenv("WS")):1<<30; // v k t record secs seed stallsecs maxper out lo hi maxcols
  v=atoi(argv[1]);k=atoi(argv[2]);int tt=atoi(argv[3]);t=atoi(getenv("MM"));long rec=atol(argv[4]);double secs=atof(argv[5]);u64 sd=atoll(argv[6]);double stall=atof(argv[7]),maxp=atof(argv[8]);string out=argv[9];
  double lo=atof(argv[10]),hi=atof(argv[11]);long maxcols=atol(argv[12]);u64 GS=strtoull(argv[13],0,10);long subcols=atol(argv[14]);
  for(int n=0;n<100;n++){B[n][0]=1;for(int r=1;r<9;r++)B[n][r]=n?B[n-1][r-1]+B[n-1][r]:0;}
  static u64 C[65][14];for(int n=0;n<65;n++){C[n][0]=1;for(int r=1;r<14;r++)C[n][r]=n?C[n-1][r-1]+C[n-1][r]:0;}
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  u64 NK=C[v][k]; lo=max(lo,(double)NK/maxcols); long gbest=LONG_MAX;bool fixedg=getenv("GSEED");u64 run=0; vector<u64> seen; set<vector<int>> sigs;
  
  vector<Perm> cur,Gbest; vector<u64> bestR; long curbest=LONG_MAX; unordered_set<u64> init; int fails=0; vector<vector<u8>> bestB; double st0=stall;
  auto srank=[&](const u8*q){u64 z=0;for(int i=0;i<k;i++)z+=C[q[i]][i+1];return z;};
  if(getenv("INITF")){FILE*f=fopen(getenv("INITF"),"r");int x;vector<u8> bb;while(fscanf(f,"%d",&x)==1){bb.push_back(x-1);if((int)bb.size()==k){sort(bb.begin(),bb.end());bestR.push_back(srank(bb.data()));bb.clear();}}fclose(f);curbest=gbest=bestR.size();}
  while(el()<secs){run++;vector<Perm> gen; u64 gs=GS;
    if(cur.empty()){CURGS=GS;seed(GS);if(!randgroup(gen,lo,hi)){puts("bad gseed");return 1;}Gbest=G;if(bestR.size()){ // keep only the elements that preserve the starting cover
      {unordered_set<u64> I(bestR.begin(),bestR.end());vector<Perm> K;vector<vector<int>> bl;for(u64 r:bestR){vector<int> b(k);u64 z=r;int n=v-1;for(int i=k;i>=1;i--){while(C[n][i]>z)n--;b[i-1]=n;z-=C[n][i];n--;}bl.push_back(b);}
       for(auto&p:G){bool ok=true;for(auto&b:bl){u8 q[14];for(int i=0;i<k;i++)q[i]=p[b[i]];sort(q,q+k);if(!I.count(srank(q))){ok=false;break;}}if(ok)K.push_back(p);}G=K;Gbest=K;printf("stabiliser %zu\n",K.size());fflush(stdout);}
      cur=G;seed(sd*7919);continue;}cur=G;}
    else { // random proper subgroup of Gbest
      if(run<3)seed(sd*7919+run); int ne=1+ri(3);for(int i=0;i<ne;i++)gen.push_back(Gbest[ri(Gbest.size())]);closure(gen,1000000);
      if(G.size()>=Gbest.size()&&ri(6))continue; if(G.size()*6<Gbest.size()&&ri(12))continue; if((double)NK/G.size()>subcols){if(++fails>20000)break;continue;} fails=0; init.clear();for(u64 r:bestR)init.insert(r); desc="sub of "+to_string(Gbest.size()); }
    vector<Perm> genc=gen; int g=G.size(); orbits(gen); vector<int> initc;
double ts=el();
    // enumerate block orbits
    seen.assign(NK/64+1,0); vector<array<u8,13>> cols;vector<int> len; {vector<int>c(k);iota(c.begin(),c.end(),0);u8 q[14];u64 r=0; // colex enumeration
      while(1){ if(!(seen[r>>6]>>(r&63)&1)){int cnt=0;for(auto&p:G){for(int i=0;i<k;i++){u8 y=p[c[i]];int j=i;while(j>0&&q[j-1]>y){q[j]=q[j-1];j--;}q[j]=y;}u64 z=0;for(int i=0;i<k;i++)z+=C[q[i]][i+1];if(!(seen[z>>6]>>(z&63)&1)){seen[z>>6]|=1ULL<<(z&63);cnt++;}}array<u8,13>a{};for(int i=0;i<k;i++)a[i]=c[i];if(!init.empty()&&init.count(r))initc.push_back(cols.size());cols.push_back(a);len.push_back(cnt);}
        r++;int i=0;while(i<k-1&&c[i]+1==c[i+1]){c[i]=i;i++;}c[i]++;if(c[k-1]>=v)break;}}
    int n=cols.size(); vector<vector<int>> rc(NO); vector<int> cs(n+1,0),cr; {
      vector<int> st(NO,-1); vector<u8> comp; u8 q[9];
      for(int j=0;j<n;j++){ comp.clear(); {int a=0;for(int x=0;x<v;x++){if(a<k&&cols[j][a]==x)a++;else comp.push_back(x);}}
        int cz=comp.size();
        for(int i=tt;i<=min(k,t);i++){int r=t-i; if(r>cz)continue; vector<int> A(i),Bb(r);iota(A.begin(),A.end(),0);
          while(1){ iota(Bb.begin(),Bb.end(),0);
            while(1){ int a=0,b=0,p=0; while(a<i||b<r){ if(b>=r||(a<i&&cols[j][A[a]]<comp[Bb[b]]))q[p++]=cols[j][A[a++]];else q[p++]=comp[Bb[b++]]; }
              int o=orb[rk(q)]; if(st[o]!=j){st[o]=j;cr.push_back(o);rc[o].push_back(j);}
              int z=r-1;while(z>=0&&Bb[z]==cz-r+z)z--; if(z<0)break; Bb[z]++;for(int y=z+1;y<r;y++)Bb[y]=Bb[y-1]+1; }
            int z=i-1;while(z>=0&&A[z]==k-i+z)z--; if(z<0)break; A[z]++;for(int y=z+1;y<i;y++)A[y]=A[y-1]+1; } }
        cs[j+1]=cr.size();}
    }
    double tb=el()-ts;
    vector<int> cnt(NO,0),uw(NO,0);vector<float> w(NO,1);vector<double> sc(n,0);vector<char> in(n,0);vector<long> tm(n,0);vector<int> sol,pos(n,-1),ul,up(NO,-1);long tot=0;
    vector<float> il(n);for(int j=0;j<n;j++)il[j]=1.0f/len[j];
    for(int o=0;o<NO;o++){up[o]=ul.size();ul.push_back(o);for(int j:rc[o])sc[j]+=1;}
    auto flip=[&](int j){ if(!in[j]){in[j]=1;pos[j]=sol.size();sol.push_back(j);tot+=len[j];double old=sc[j];for(int e=cs[j];e<cs[j+1];e++){int o=cr[e];int c=++cnt[o];float W=w[o];if(c==1){for(int x:rc[o])sc[x]-=W;ul[up[o]]=ul.back();up[ul.back()]=up[o];ul.pop_back();up[o]=-1;}else if(c==2){for(int x:rc[o])if(in[x]&&x!=j)sc[x]+=W;}}sc[j]=-old;}
      else{in[j]=0;sol[pos[j]]=sol.back();pos[sol.back()]=pos[j];sol.pop_back();tot-=len[j];double old=sc[j];for(int e=cs[j];e<cs[j+1];e++){int o=cr[e];int c=--cnt[o];float W=w[o];if(c==0){for(int x:rc[o])sc[x]+=W;up[o]=ul.size();ul.push_back(o);}else if(c==1){for(int x:rc[o])if(in[x])sc[x]-=W;}}sc[j]=-old;}};
    // sc semantics: out: gain (>=0); in: -loss
    for(int j:initc)flip(j); if(initc.size()&&!ul.empty())puts("INIT NOT COVER");
    long best=LONG_MAX;double tl=el(),tr=tl;long it=0; vector<int> bs;
    while(1){it++;if(!(it&31)){double e=el();if(e-tl>stall||e-tr>maxp||e>secs+30)break;}
      if(ul.empty()){ // drop redundants
        for(size_t i=0;i<sol.size();)if(sc[sol[i]]>-0.5)flip(sol[i]);else i++;
        if(tot<best){best=tot;tl=el();bs=sol;}
        int b=-1;double bv=-1e300;for(int j:sol){double x=sc[j]*il[j];if(x>bv){bv=x;b=j;}}flip(b);continue;}
      // remove one more
      {int b=-1;double bv=-1e300;int tries=sol.size()>50?50:sol.size();bool all=tries==(int)sol.size();for(int q=0;q<tries;q++){int j=sol[all?q:ri(sol.size())];if(tm[j]>it)continue;double x=sc[j]*il[j];if(x>bv||(x==bv&&(rnd()&1))){bv=x;b=j;}}if(b>=0){flip(b);tm[b]=it+2;}}
      while(!ul.empty()){int o=ul[ri(ul.size())];int b=-1;double bv=-1;for(int j:rc[o]){if(tm[j]>it)continue;double x=sc[j]*il[j];if(x>bv||(x==bv&&(rnd()&3)==0)){bv=x;b=j;}}if(b<0)break;if(tot+len[b]>=best)break;flip(b);tm[b]=it+1+ri(3);
        if((int)ul.size()<=WS)for(int q:ul){w[q]+=1;for(int x:rc[q])sc[x]+=1;}else for(int z=0;z<WS;z++){int q=ul[ri(ul.size())];w[q]+=1;for(int x:rc[q])sc[x]+=1;}}
    }
    if(best<curbest){curbest=best;bestR.clear();Gbest=G;for(int j:bs)for(auto&p:G){u8 q[14];for(int i=0;i<k;i++)q[i]=p[cols[j][i]];sort(q,q+k);bestR.push_back(srank(q));}sort(bestR.begin(),bestR.end());bestR.erase(unique(bestR.begin(),bestR.end()),bestR.end());if((long)bestR.size()!=best)printf("MISMATCH\n");}if(best<gbest){gbest=best;FILE*f=fopen((out+".txt").c_str(),"w");for(int j:bs){set<vector<u8>> im;for(auto&p:G){vector<u8>q(k);for(int i=0;i<k;i++)q[i]=p[cols[j][i]];sort(q.begin(),q.end());im.insert(q);}for(auto&q:im){for(int i=0;i<k;i++)fprintf(f,"%d ",q[i]+1);fputc('\n',f);}}fclose(f);}
    printf("%ld rec %ld ratio %.4f |G|=%d orbs %d nT %d ncol %d it %ld gseed %llu %s build %.1f t=%.0f\n",best,rec,(double)best/rec,g,(int)bs.size(),NO,n,it,(unsigned long long)gs,desc.c_str(),tb,el());fflush(stdout);
  }
  printf("BEST %ld rec %ld ratio %.4f\n",gbest,rec,(double)gbest/rec);
}
