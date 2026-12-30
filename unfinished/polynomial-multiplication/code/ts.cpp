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
  NN=N*N; for(int k=0;k<2*N-1;k++){ M h; memset(&h,0,sizeof h); for(int i=0;i<N;i++){int j=k-i; if(j>=0&&j<N){int bit=i*N+j; h.p[bit>>6]|=1ULL<<(bit&63);} } H.push_back(h);}
  // candidates: projective points (leading coeff 1)
  vector<vector<int>> C; vector<M> CM;
  { vector<int> u(N,0); long tot=1; for(int i=0;i<N;i++) tot*=P; for(long x=1;x<tot;x++){ long y=x; for(int i=0;i<N;i++){u[i]=y%P;y/=P;} int l=0; for(int i=0;i<N;i++) if(u[i]){l=u[i];break;} if(l!=1) continue; C.push_back(u); CM.push_back(rank1(u,u)); } }
  int NC=C.size(); fprintf(stderr,"%d candidates\n",NC);
  vector<int> cur(R); vector<char> in(NC,0);
  for(int t=0;t<R;t++){ int c; do c=rng()%NC; while(in[c]); in[c]=1; cur[t]=c; }
  auto evalS=[&](const vector<int>&S){ Basis B; for(int c:S) B.reduce(CM[c],true); int d=0; for(auto&h:H) if(B.reduce(h,true)) d++; return d; };
  int f=evalS(cur), best=f; vector<int> tabu(NC,0); long long it=0; auto t0=chrono::steady_clock::now(); int sinceImp=0;
  while(true){ it++;
    double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(el>secs) break;
    // full neighbourhood: remove position i, add candidate c
    int bf=1<<30; vector<pair<int,int>> bm;
    vector<int> S=cur;
    for(int i=0;i<R;i++){ int old=S[i];
      // precompute basis of S without i
      Basis B0; for(int t=0;t<R;t++) if(t!=i) B0.reduce(CM[S[t]],true);
      for(int c=0;c<NC;c++){ if(in[c]) continue; bool isTabu = tabu[c]>it;
        Basis B=B0; B.reduce(CM[c],true); int d=0; for(auto&h:H) if(B.reduce(h,true)) d++;
        if(isTabu && d>=best) continue;
        if(d<bf){bf=d;bm.clear();} if(d==bf) bm.push_back({i,c}); }
      S[i]=old; }
    if(bm.empty()) continue;
    auto mv=bm[rng()%bm.size()]; int i=mv.first,c=mv.second; int old=cur[i];
    in[old]=0; tabu[old]=it+tabuLen+rng()%tabuLen; in[c]=1; cur[i]=c; f=bf;
    if(f<best){ best=f; sinceImp=0; fprintf(stderr,"defect %d at it %lld (%.1fs)\n",best,it,el);} else sinceImp++;
    if(f==0) break;
    if(sinceImp>2000){ // perturb
      for(int k=0;k<R/4;k++){ int i2=rng()%R; int c2; do c2=rng()%NC; while(in[c2]); in[cur[i2]]=0; in[c2]=1; cur[i2]=c2; } f=evalS(cur); sinceImp=0; }
  }
  if(f==0){ FILE*fo=fopen(out.c_str(),"w"); fprintf(fo,"{\"p\":%d,\"n\":%d,\"rank\":%d,\"points\":[\n",P,N,R); for(int t=0;t<R;t++){ fprintf(fo,"["); for(int i=0;i<N;i++) fprintf(fo,"%d%s",C[cur[t]][i],i+1<N?",":""); fprintf(fo,"]%s\n",t+1<R?",":""); } fprintf(fo,"]}\n"); fclose(fo); fprintf(stderr,"FOUND rank %d after %lld its\n",R,it); return 0; }
  fprintf(stderr,"fail best defect %d its %lld\n",best,it); return 1;
}
