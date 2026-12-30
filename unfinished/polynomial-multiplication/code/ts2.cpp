// Local search: choose r rank-one n x n matrices u v^T over GF(p) whose span contains all Hankel
// matrices H_k (H_k[i][j]=[i+j==k]). Then the bilinear algorithm for full poly product has r mults.
// Usage: ls p n r seed outfile [secs] [sym]
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64;
const int W=2; int P,N,R,NN; bool SYM=false;
struct M { u64 p[W], m[W]; }; // F2: only p used
static inline bool zero(const M&a){for(int w=0;w<W;w++) if(a.p[w]|a.m[w]) return false; return true;}
static inline void add(M&a,const M&b){ for(int w=0;w<W;w++){ if(P==2){a.p[w]^=b.p[w];continue;} u64 ap=a.p[w],am=a.m[w],bp=b.p[w],bm=b.m[w];
  u64 az=~(ap|am), bz=~(bp|bm); a.p[w]=(ap&bz)|(az&bp)|(am&bm); a.m[w]=(am&bz)|(az&bm)|(ap&bp);} }
static inline void sub(M&a,const M&b){ M nb; for(int w=0;w<W;w++){nb.p[w]=b.m[w]; nb.m[w]=b.p[w];} if(P==2){add(a,b);return;} add(a,nb);}
static inline int lowbit(const M&a, int&val){ for(int w=0;w<W;w++){ u64 x=a.p[w]|a.m[w]; if(x){ int b=__builtin_ctzll(x); val=(a.p[w]>>b)&1?1:2; return w*64+b; } } return -1; }
static inline int get(const M&a,int bit){ int w=bit>>6,b=bit&63; if((a.p[w]>>b)&1) return 1; if((a.m[w]>>b)&1) return 2; return 0; }
// basis with pivot positions
struct Basis { M rows[160]; int piv[160]; int pv[160]; int n=0;
  // reduce x by basis; returns true if x becomes nonzero (independent) and inserts it
  bool reduce(M x, bool insert){
    for(int i=0;i<n;i++){ int v=get(x,piv[i]); if(v){ if(P==2||v==pv[i]) sub(x,rows[i]); else add(x,rows[i]); } }
    int val; int b=lowbit(x,val); if(b<0) return false;
    if(insert){ // eliminate this new pivot from existing rows to keep reduced form
      for(int i=0;i<n;i++){ int v=get(rows[i],b); if(v){ if(P==2||v==val) sub(rows[i],x); else add(rows[i],x);} }
      rows[n]=x; piv[n]=b; pv[n]=val; n++; }
    return true; }
};
vector<int> U; // vector entries
static M rank1(const vector<int>&u,const vector<int>&v){ M r; memset(&r,0,sizeof r); for(int i=0;i<N;i++) if(u[i]) for(int j=0;j<N;j++) if(v[j]){ int val=(u[i]*v[j])%P; int bit=i*N+j; if(val==1) r.p[bit>>6]|=1ULL<<(bit&63); else r.m[bit>>6]|=1ULL<<(bit&63);} return r; }
vector<M> H;
mt19937_64 rng;
struct Elem{ vector<int> u,v; M m; };
static void randvec(vector<int>&u){ do{ for(int i=0;i<N;i++) u[i]=rng()%P; }while(all_of(u.begin(),u.end(),[](int x){return x==0;})); }
static int defect(const vector<Elem>&S, int &dimS){ Basis B; for(auto&e:S) B.reduce(e.m,true); dimS=B.n; int d=0; for(auto&h:H) if(B.reduce(h,true)) d++; return d; }
int main(int argc,char**argv){
  P=atoi(argv[1]); N=atoi(argv[2]); R=atoi(argv[3]); rng.seed(atoll(argv[4])); string out=argv[5]; double secs=argc>6?atof(argv[6]):60; int tabuLen=argc>7?atoi(argv[7]):10;
  NN=N*N;
  if(getenv("MOD")){ // multiplication modulo monic m (coeffs low->high, length N+1): targets T_k[i][j]=[x^k] x^(i+j) mod m
    vector<int> m; { string ms=getenv("MOD"); for(char ch: ms) if(isdigit(ch)) m.push_back(ch-'0'); }
    vector<vector<int>> pw(2*N-1, vector<int>(N,0));
    for(int e=0;e<2*N-1;e++){ vector<int> a(2*N,0); a[e]=1; for(int d=2*N-1; d>=N; d--){ int c=a[d]%P; if(c){ for(int j=0;j<=N;j++) a[d-N+j]=((a[d-N+j]-c*m[j])%P+P)%P; } } for(int j=0;j<N;j++) pw[e][j]=a[j]; }
    for(int k=0;k<N;k++){ M h; memset(&h,0,sizeof h); for(int i=0;i<N;i++) for(int j=0;j<N;j++){ int v=pw[i+j][k]; int bit=i*N+j; if(v==1) h.p[bit>>6]|=1ULL<<(bit&63); else if(v==2) h.m[bit>>6]|=1ULL<<(bit&63);} H.push_back(h);} }
  else if(getenv("UNBAL")){ int m2=atoi(getenv("UNBAL")); for(int k=0;k<N+m2-1;k++){ M h; memset(&h,0,sizeof h); for(int i=0;i<N;i++){int j=k-i; if(j>=0&&j<m2){int bit=i*N+j; h.p[bit>>6]|=1ULL<<(bit&63);} } H.push_back(h);} }
  else for(int k=0;k<2*N-1;k++){ M h; memset(&h,0,sizeof h); for(int i=0;i<N;i++){int j=k-i; if(j>=0&&j<N){int bit=i*N+j; h.p[bit>>6]|=1ULL<<(bit&63);} } H.push_back(h);}
  // candidates: projective points (leading coeff 1)
  vector<vector<int>> C; vector<M> CM;
  { vector<int> u(N,0); long tot=1; for(int i=0;i<N;i++) tot*=P; for(long x=1;x<tot;x++){ long y=x; for(int i=0;i<N;i++){u[i]=y%P;y/=P;} int l=0; for(int i=0;i<N;i++) if(u[i]){l=u[i];break;} if(l!=1) continue; C.push_back(u); CM.push_back(rank1(u,u)); } }
  vector<vector<int>> CV=C; // second factor (same as C when symmetric)
  if(getenv("NONSYM")){ vector<vector<int>> A=C, B2; vector<M> M2; CV.clear(); C.clear(); int m2 = getenv("UNBAL")? atoi(getenv("UNBAL")) : N; for(auto&u:A) for(auto&v:A){ bool okv=true; for(int j=m2;j<N;j++) if(v[j]) okv=false; if(!okv) continue; C.push_back(u); CV.push_back(v); M2.push_back(rank1(u,v)); } CM=M2; }
  int NC=C.size(); fprintf(stderr,"%d candidates\n",NC);
  vector<int> cur(R); vector<char> in(NC,0);
  if(getenv("GREEDY")){ // randomized greedy: add the candidate that most increases coverage of H
    Basis B; for(int t=0;t<R;t++){ int d0=0; Basis BR=B; for(auto&h:H) if(BR.reduce(h,true)) d0++;
      vector<int> good, ok; for(int c=0;c<NC;c++){ if(in[c]) continue; if(!B.reduce(CM[c],false)) continue; if(!BR.reduce(CM[c],false)) good.push_back(c); else ok.push_back(c);} 
      int c = !good.empty()? good[rng()%good.size()] : ok[rng()%ok.size()]; in[c]=1; cur[t]=c; B.reduce(CM[c],true); } }
  else if(getenv("SEED")){ FILE*f=fopen(getenv("SEED"),"r"); int cnt; if(fscanf(f,"%d",&cnt)!=1) return 5; map<vector<int>,int> idx; for(int c=0;c<NC;c++){ vector<int> kk=C[c]; kk.insert(kk.end(),CV[c].begin(),CV[c].end()); idx[kk]=c; } vector<int> pool;
    for(int t=0;t<cnt;t++){ vector<int> u(N); for(int i=0;i<N;i++){ if(fscanf(f,"%d",&u[i])!=1) return 5; u[i]%=P; } int l=0; for(int i=0;i<N;i++) if(u[i]){l=u[i];break;} if(l==2) for(int i=0;i<N;i++) u[i]=(u[i]*2)%P; vector<int> uu=u; uu.insert(uu.end(),u.begin(),u.end()); auto it2=idx.find(uu); if(it2!=idx.end() && !count(pool.begin(),pool.end(),it2->second)) pool.push_back(it2->second); }
    fclose(f); shuffle(pool.begin(),pool.end(),rng); int t=0; for(;t<R && t<(int)pool.size();t++){ in[pool[t]]=1; cur[t]=pool[t]; } for(;t<R;t++){ int c; do c=rng()%NC; while(in[c]); in[c]=1; cur[t]=c; } fprintf(stderr,"seeded %zu points\n",pool.size()); }
  else for(int t=0;t<R;t++){ int c; do c=rng()%NC; while(in[c]); in[c]=1; cur[t]=c; }
  auto evalS=[&](const vector<int>&S){ Basis B; for(int c:S) B.reduce(CM[c],true); int d=0; for(auto&h:H) if(B.reduce(h,true)) d++; return d; };
  int f=evalS(cur), best=f; vector<int> tabu(NC,0); long long it=0; auto t0=chrono::steady_clock::now(); int sinceImp=0;
  while(true){ it++;
    double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(el>secs) break;
    // full neighbourhood: remove position i, add candidate c
    int bf=1<<30; vector<pair<int,int>> bm;
    vector<int> S=cur;
    for(int i=0;i<R;i++){
      Basis B0; for(int t=0;t<R;t++) if(t!=i) B0.reduce(CM[S[t]],true);
      Basis BR=B0; int d0=0; for(auto&h:H) if(BR.reduce(h,true)) d0++;
      if(d0-1>bf) continue;
      for(int c=0;c<NC;c++){ if(in[c]) continue; bool isTabu = tabu[c]>it;
        int d = d0;
        if(!BR.reduce(CM[c],false) && B0.reduce(CM[c],false)) d=d0-1;
        if(isTabu && d>=best) continue;
        if(d<bf){bf=d;bm.clear();} if(d==bf) bm.push_back({i,c}); }
    }
    if(bm.empty()) continue;
    auto mv=bm[rng()%bm.size()]; int i=mv.first,c=mv.second; int old=cur[i];
    in[old]=0; tabu[old]=it+tabuLen+rng()%tabuLen; in[c]=1; cur[i]=c; f=bf;
    if(f<best){ best=f; sinceImp=0; fprintf(stderr,"defect %d at it %lld (%.1fs)\n",best,it,el);} else sinceImp++;
    if(f==0) break;
    if(sinceImp>2000){ // perturb
      for(int k=0;k<R/4;k++){ int i2=rng()%R; int c2; do c2=rng()%NC; while(in[c2]); in[cur[i2]]=0; in[c2]=1; cur[i2]=c2; } f=evalS(cur); sinceImp=0; }
  }
  if(f==0){ FILE*fo=fopen(out.c_str(),"w"); fprintf(fo,"{\"p\":%d,\"n\":%d,\"rank\":%d,\"points\":[\n",P,N,R); for(int t=0;t<R;t++){ fprintf(fo,"["); for(int i=0;i<N;i++) fprintf(fo,"%d%s",C[cur[t]][i],i+1<N?",":""); fprintf(fo,"]%s\n",t+1<R?",":""); } fprintf(fo,"],\"second\":[\n"); for(int t=0;t<R;t++){ fprintf(fo,"["); for(int i=0;i<N;i++) fprintf(fo,"%d%s",CV[cur[t]][i],i+1<N?",":""); fprintf(fo,"]%s\n",t+1<R?",":""); } fprintf(fo,"]}\n"); fclose(fo); fprintf(stderr,"FOUND rank %d after %lld its\n",R,it); return 0; }
  fprintf(stderr,"fail best defect %d its %lld\n",best,it); return 1;
}
