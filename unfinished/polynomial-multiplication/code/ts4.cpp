// Tabu search for symmetric (or nonsymmetric) bilinear algorithms over GF(4) for a bilinear map
// given by target slices (TARGET file: K N then K*N*N values 0..3; 2=w, 3=w^2). N^2 <= 128.
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64; const int W=2;
int N,R,K;
struct M{ u64 l[W],h[W]; };
static int MUL[4][4]={{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}}; static int INV[4]={0,1,3,2};
static inline void axpy(M&x,const M&y,int c){ // x += c*y
  for(int w=0;w<W;w++){ u64 lo=y.l[w],hi=y.h[w],nl,nh; if(c==1){nl=lo;nh=hi;} else if(c==2){nl=hi;nh=lo^hi;} else if(c==3){nl=lo^hi;nh=lo;} else {nl=nh=0;} x.l[w]^=nl; x.h[w]^=nh; } }
static inline void scale(M&x,int c){ M z; memset(&z,0,sizeof z); axpy(z,x,c); x=z; }
static inline int get(const M&x,int b){ return ((x.l[b>>6]>>(b&63))&1) | (((x.h[b>>6]>>(b&63))&1)<<1); }
static inline int lowbit(const M&x){ for(int w=0;w<W;w++){ u64 t=x.l[w]|x.h[w]; if(t) return w*64+__builtin_ctzll(t);} return -1; }
static inline bool zero(const M&x){ return lowbit(x)<0; }
struct Basis{ M rows[160]; int piv[160]; int n=0;
  bool reduce(M x,bool ins){ for(int i=0;i<n;i++){ int v=get(x,piv[i]); if(v) axpy(x,rows[i],v); } int b=lowbit(x); if(b<0) return false;
    if(ins){ scale(x,INV[get(x,b)]); for(int i=0;i<n;i++){ int v=get(rows[i],b); if(v) axpy(rows[i],x,v);} rows[n]=x; piv[n]=b; n++; } return true; } };
static M rank1(const vector<int>&u,const vector<int>&v){ M r; memset(&r,0,sizeof r); for(int i=0;i<N;i++) for(int j=0;j<N;j++){ int c=MUL[u[i]][v[j]]; int b=i*N+j; if(c&1) r.l[b>>6]|=1ULL<<(b&63); if(c&2) r.h[b>>6]|=1ULL<<(b&63);} return r; }
int main(int argc,char**argv){
  R=atoi(argv[1]); mt19937_64 rng(atoll(argv[2])); string out=argv[3]; double secs=atof(argv[4]); int tabuLen=10;
  FILE*f=fopen(getenv("TARGET"),"r"); if(fscanf(f,"%d %d",&K,&N)!=2) return 2; vector<M> H(K);
  for(int k=0;k<K;k++){ memset(&H[k],0,sizeof(M)); for(int i=0;i<N;i++)for(int j=0;j<N;j++){int c; if(fscanf(f,"%d",&c)!=1) return 2; int b=i*N+j; if(c&1) H[k].l[b>>6]|=1ULL<<(b&63); if(c&2) H[k].h[b>>6]|=1ULL<<(b&63);} } fclose(f);
  vector<vector<int>> P1; { long tot=1; for(int i=0;i<N;i++) tot*=4; vector<int> u(N); for(long x=1;x<tot;x++){ long y=x; for(int i=0;i<N;i++){u[i]=y%4;y/=4;} int l=0; for(int i=0;i<N;i++) if(u[i]){l=u[i];break;} if(l==1) P1.push_back(u);} }
  vector<vector<int>> CU,CV; vector<M> CM; bool ns=getenv("NONSYM");
  if(ns){ for(auto&u:P1) for(auto&v:P1){ CU.push_back(u); CV.push_back(v); CM.push_back(rank1(u,v)); } }
  else for(auto&u:P1){ CU.push_back(u); CV.push_back(u); CM.push_back(rank1(u,u)); }
  int NC=CM.size(); fprintf(stderr,"%d candidates\n",NC);
  vector<int> cur(R); vector<char> in(NC,0); for(int t=0;t<R;t++){ int c; do c=rng()%NC; while(in[c]); in[c]=1; cur[t]=c; }
  auto evalS=[&](){ Basis B; for(int c:cur) B.reduce(CM[c],true); int d=0; for(auto&h:H) if(B.reduce(h,true)) d++; return d; };
  int fcur=evalS(), best=fcur; vector<long> tabu(NC,0); long it=0; int since=0; auto t0=chrono::steady_clock::now();
  while(fcur>0){ it++; double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(el>secs) break;
    int bf=1<<30; vector<pair<int,int>> bm;
    for(int i=0;i<R;i++){ Basis B0; for(int t=0;t<R;t++) if(t!=i) B0.reduce(CM[cur[t]],true); Basis BR=B0; int d0=0; for(auto&h:H) if(BR.reduce(h,true)) d0++;
      if(d0-1>bf) continue;
      for(int c=0;c<NC;c++){ if(in[c]) continue; int d=d0; if(!BR.reduce(CM[c],false) && B0.reduce(CM[c],false)) d=d0-1; if(tabu[c]>it && d>=best) continue; if(d<bf){bf=d;bm.clear();} if(d==bf) bm.push_back({i,c}); } }
    if(bm.empty()) continue; auto mv=bm[rng()%bm.size()]; in[cur[mv.first]]=0; tabu[cur[mv.first]]=it+tabuLen+rng()%tabuLen; in[mv.second]=1; cur[mv.first]=mv.second; fcur=bf;
    if(fcur<best){best=fcur; since=0; fprintf(stderr,"defect %d at it %ld (%.1fs)\n",best,it,el);} else since++;
    if(since>2000){ for(int k=0;k<R/4;k++){ int i2=rng()%R; int c2; do c2=rng()%NC; while(in[c2]); in[cur[i2]]=0; in[c2]=1; cur[i2]=c2;} fcur=evalS(); since=0; }
  }
  if(fcur==0){ FILE*fo=fopen(out.c_str(),"w"); fprintf(fo,"{\"q\":4,\"n\":%d,\"rank\":%d,\"u\":[",N,R); for(int t=0;t<R;t++){ fprintf(fo,"%s[",t?",":""); for(int i=0;i<N;i++) fprintf(fo,"%d%s",CU[cur[t]][i],i+1<N?",":""); fprintf(fo,"]"); } fprintf(fo,"],\"v\":["); for(int t=0;t<R;t++){ fprintf(fo,"%s[",t?",":""); for(int i=0;i<N;i++) fprintf(fo,"%d%s",CV[cur[t]][i],i+1<N?",":""); fprintf(fo,"]"); } fprintf(fo,"]}\n"); fclose(fo); fprintf(stderr,"FOUND rank %d\n",R); return 0; }
  fprintf(stderr,"fail best %d\n",best); return 1;
}
