// Flip-graph random walk for tensor rank over GF(p), p in {2,3}.
// Tensor: polynomial multiplication. mode P (full): T[i][j][i+j]=1, dims n,n,2n-1.
// Usage: flip p n target seed outprefix [maxsteps] [plateau] [mode]
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64;
static int P, N, D[3]; static int TT[32][32][32];
struct Vec { uint8_t a[32]; };
static inline u64 hv(const Vec&v,int d){u64 h=1469598103934665603ULL;for(int i=0;i<d;i++){h^=v.a[i]+1;h*=1099511628211ULL;}return h;}
static inline bool isz(const Vec&v,int d){for(int i=0;i<d;i++)if(v.a[i])return false;return true;}
static inline int lead(const Vec&v,int d){for(int i=0;i<d;i++)if(v.a[i])return v.a[i];return 0;}
static inline void scal(Vec&v,int d,int c){for(int i=0;i<d;i++)v.a[i]=(v.a[i]*c)%P;}
static inline int inv(int c){return P==2?1:(c==1?1:2);} // GF(3): 2*2=4=1
// x += c*y
static inline void axpy(Vec&x,const Vec&y,int d,int c){for(int i=0;i<d;i++)x.a[i]=(x.a[i]+c*y.a[i])%P;}
struct Term{ Vec v[3]; u64 h[3]; };
// normalize: slots 0,1 leading coeff 1, scalar into slot 2; h[2] is hash of normalized slot 2
static void norm(Term&t){
  for(int s=0;s<2;s++){int l=lead(t.v[s],D[s]); if(l&&l!=1){scal(t.v[s],D[s],inv(l)); scal(t.v[2],D[2],l);} }
  for(int s=0;s<2;s++) t.h[s]=hv(t.v[s],D[s]);
  int l=lead(t.v[2],D[2]); if(l<=1) t.h[2]=hv(t.v[2],D[2]); else {Vec w=t.v[2]; scal(w,D[2],inv(l)); t.h[2]=hv(w,D[2]);}
}
static bool dead(const Term&t){for(int s=0;s<3;s++) if(isz(t.v[s],D[s])) return true; return false;}
mt19937_64 rng;
vector<Term> S;
// make slot s of b equal to slot s of a (they are proportional), moving scalar into another slot o
static void align(const Term&a, Term&b, int s, int o){
  int la=lead(a.v[s],D[s]), lb=lead(b.v[s],D[s]); // b.v[s] = (lb/la) a.v[s]
  int c=(lb*inv(la))%P; if(c==1) return;
  b.v[s]=a.v[s]; scal(b.v[o],D[o],c);
}
// try merge term i with any other sharing two slots; returns true if rank dropped
static bool tryMerge(int i){
  for(size_t j=0;j<S.size();j++){ if((int)j==i) continue;
    int eq=0, diff=-1; for(int s=0;s<3;s++){ if(S[i].h[s]==S[j].h[s]) eq++; else diff=s; }
    if(eq>=2){ if(eq==3) diff=2;
      int s1=(diff+1)%3, s2=(diff+2)%3;
      Term &a=S[i], b=S[j];
      align(a,b,s1,diff); align(a,b,s2,diff);
      axpy(a.v[diff],b.v[diff],D[diff],1); norm(a);
      S[j]=S.back(); S.pop_back(); if((size_t)i==S.size()) i=j;
      if(dead(S[i])){ S[i]=S.back(); S.pop_back(); }
      return true; } }
  return false;
}
static void cleanup(){ bool ch=true; while(ch){ ch=false; for(size_t i=0;i<S.size();i++){ if(dead(S[i])){S[i]=S.back();S.pop_back();ch=true;break;} if(tryMerge(i)){ch=true;break;} } } }
// flip: pick random pair sharing a slot. returns false if none found in tries
static bool flip(){
  int r=S.size();
  for(int tries=0;tries<64;tries++){
    int i=rng()%r, s=rng()%3;
    int cand[256], nc=0;
    for(int j=0;j<r;j++) if(j!=i && S[j].h[s]==S[i].h[s]) cand[nc++]=j;
    if(!nc) continue;
    int j=cand[rng()%nc];
    int o=(s+1+rng()%2)%3, q=3-s-o; // modify slot o of i (add lambda*b.o), slot q of j
    Term &a=S[i], &b=S[j];
    align(a,b,s,q);
    int lam = P==2?1:1+rng()%2;
    // a: x⊗y1⊗z1 ; b: x⊗y2⊗z2 with o=y-slot, q=z-slot
    // a' = x⊗(y1+lam*y2)⊗z1 ; b' = x⊗y2⊗(z2 - lam*z1)
    axpy(a.v[o],b.v[o],D[o],lam);
    axpy(b.v[q],a.v[q],D[q],(P-lam)%P);
    norm(a); norm(b);
    bool red=false;
    if(dead(S[i])||dead(S[j])) red=true;
    if(red||tryMerge(i)||tryMerge(j)) { cleanup(); }
    return true;
  }
  return false;
}
static void plusT(){
  int r=S.size(); if(r<2) return;
  for(int t=0;t<100;t++){
    int i=rng()%r, j=rng()%r; if(i==j) continue;
    if(S[i].h[0]==S[j].h[0]||S[i].h[1]==S[j].h[1]||S[i].h[2]==S[j].h[2]) continue;
    int s=rng()%3, o=(s+1)%3, q=(s+2)%3;
    // a⊗b⊗c + a'⊗b'⊗c' = (a-a')⊗b⊗c + a'⊗b⊗c + a'⊗b'⊗c'
    Term A=S[i], B=S[j], C;
    C.v[s]=B.v[s]; C.v[o]=A.v[o]; C.v[q]=A.v[q];
    axpy(A.v[s],B.v[s],D[s],P-1);
    norm(A); norm(C); S[i]=A; S.push_back(C);
    return; }
}
static bool verify(){
  // check sum equals tensor
  static int T[32][32][32]; memset(T,0,sizeof T);
  for(auto&t:S) for(int i=0;i<D[0];i++) if(t.v[0].a[i]) for(int j=0;j<D[1];j++) if(t.v[1].a[j]) for(int k=0;k<D[2];k++) T[i][j][k]=(T[i][j][k]+t.v[0].a[i]*t.v[1].a[j]*t.v[2].a[k])%P;
  for(int i=0;i<D[0];i++)for(int j=0;j<D[1];j++)for(int k=0;k<D[2];k++) if(T[i][j][k]!=TT[i][j][k]) return false;
  return true;
}
static void save(const string&fn){
  FILE*f=fopen(fn.c_str(),"w"); fprintf(f,"{\"p\":%d,\"n\":%d,\"rank\":%zu,\"terms\":[\n",P,N,S.size());
  for(size_t t=0;t<S.size();t++){ fprintf(f,"["); for(int s=0;s<3;s++){ fprintf(f,"["); for(int i=0;i<D[s];i++) fprintf(f,"%d%s",S[t].v[s].a[i],i+1<D[s]?",":""); fprintf(f,"]%s",s<2?",":""); } fprintf(f,"]%s\n",t+1<S.size()?",":""); }
  fprintf(f,"]}\n"); fclose(f);
}
int main(int argc,char**argv){
  P=atoi(argv[1]); N=atoi(argv[2]); int target=atoi(argv[3]); u64 seed=atoll(argv[4]); string out=argv[5];
  long long maxsteps = argc>6? atoll(argv[6]) : 4000000000LL; long long plateau = argc>7? atoll(argv[7]) : 2000000; long long restartAfter = argc>8? atoll(argv[8]) : 200000000LL; int globalBest=1<<30; long long lastImp=0;
  rng.seed(seed);
  // argv[2]: either n (full product) or a tensor file "D0 D1 D2 \n then D0*D1*D2 ints (i,j,k order)"
  if(isdigit(argv[2][0])){ D[0]=N; D[1]=N; D[2]=2*N-1; memset(TT,0,sizeof TT); for(int i=0;i<N;i++)for(int j=0;j<N;j++) TT[i][j][i+j]=1; }
  else { FILE*f=fopen(argv[2],"r"); if(fscanf(f,"%d %d %d",&D[0],&D[1],&D[2])!=3) return 2; for(int i=0;i<D[0];i++)for(int j=0;j<D[1];j++)for(int k=0;k<D[2];k++){ if(fscanf(f,"%d",&TT[i][j][k])!=1) return 2; TT[i][j][k]=((TT[i][j][k]%P)+P)%P;} fclose(f); N=D[0]; }
  vector<Term> init;
  const char* initf=getenv("INIT");
  if(initf){ FILE*f=fopen(initf,"r"); int r; if(fscanf(f,"%d",&r)!=1) return 3; for(int t=0;t<r;t++){ Term T; memset(&T,0,sizeof T); for(int s2=0;s2<3;s2++) for(int i=0;i<D[s2];i++){int x; if(fscanf(f,"%d",&x)!=1) return 3; T.v[s2].a[i]=((x%P)+P)%P;} norm(T); init.push_back(T);} fclose(f); }
  else for(int i=0;i<D[0];i++)for(int j=0;j<D[1];j++)for(int k=0;k<D[2];k++) if(TT[i][j][k]){Term t; memset(&t,0,sizeof t); t.v[0].a[i]=1; t.v[1].a[j]=1; t.v[2].a[k]=TT[i][j][k]; norm(t); init.push_back(t);}
  S=init; if(!verify()){ fprintf(stderr,"init invalid\n"); return 4; }
  S=init; int best=S.size(); vector<Term> bestS=S;
  long long since=0; int restarts=0; long long tot=0;
  auto t0=chrono::steady_clock::now();
  while(tot<maxsteps){
    flip(); tot++; since++;
    if((int)S.size()<best){ best=S.size(); bestS=S; since=0; lastImp=tot;
      double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
      fprintf(stderr,"[seed %llu] rank %d at step %lld (%.1fs) verify=%d\n",(unsigned long long)seed,best,tot,el,(int)verify()); 
      if(best<globalBest){ globalBest=best; if(best<=target+3 || getenv("SAVEALL")) save(out+"_r"+to_string(best)+".json"); }
      if(best<=target){ save(out+"_r"+to_string(best)+".json"); return 0; }
    }
    if(tot-lastImp>restartAfter){ S=init; best=S.size(); bestS=S; lastImp=tot; since=0; fprintf(stderr,"restart at %lld (global best %d)\n",tot,globalBest); continue; }
    if(since>plateau){ // plus transition from best, or restart
      if((int)S.size()>best+2 || rng()%8==0){ S=bestS; }
      plusT(); since=0; restarts++;
    }
  }
  fprintf(stderr,"done best %d\n",best);
}
