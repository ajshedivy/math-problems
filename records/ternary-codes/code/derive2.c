// Smart shortening/puncturing of a ternary linear code.
// usage: derive genfile wmax nS nP dtarget seconds seed
// genfile: k rows of n digits (0,1,2). Enumerates all codewords with weight <= wmax (one per +-pair),
// then local search for S (shorten set, |S|=nS) and P (puncture set, |P|=nP), disjoint, minimizing the number of
// codewords c with c|S == 0 and wt(c) - |supp(c) & P| < dtarget. Prints S,P when zero violations.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <math.h>
typedef uint64_t u64;
#define NW 4
static u64 rs=88172645463325252ULL; static inline u64 rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
typedef struct { u64 P[NW], N[NW]; } vec;
static inline void vadd(vec*a,const vec*b){ for(int i=0;i<NW;i++){ u64 aP=a->P[i],aN=a->N[i],bP=b->P[i],bN=b->N[i]; u64 a0=~(aP|aN), b0=~(bP|bN);
  a->P[i]=(aP&b0)|(a0&bP)|(aN&bN); a->N[i]=(aN&b0)|(a0&bN)|(aP&bP);} }
static inline int vwt(const vec*a){int w=0;for(int i=0;i<NW;i++)w+=__builtin_popcountll(a->P[i]|a->N[i]);return w;}
static int n,k; static vec rows[64];
typedef struct { u64 s[NW]; int w; } cw;
static cw *L; static long nL, capL;
static inline int popand(const u64*a,const u64*b){int c=0;for(int i=0;i<NW;i++)c+=__builtin_popcountll(a[i]&b[i]);return c;}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); int wmax=atoi(argv[2]), nS=atoi(argv[3]), nP=atoi(argv[4]), dt=atoi(argv[5]); double secs=atof(argv[6]); rs^=atoll(argv[7])*0x9E3779B97F4A7C15ULL;
  char line[1024]; k=0; while(fgets(line,1024,f)){ int len=0; while(line[len]>='0'&&line[len]<='2') len++; if(!len) continue; n=len; memset(&rows[k],0,sizeof(vec)); for(int j=0;j<n;j++){ if(line[j]=='1') rows[k].P[j>>6]|=1ULL<<(j&63); else if(line[j]=='2') rows[k].N[j>>6]|=1ULL<<(j&63);} k++; }
  fclose(f); fprintf(stderr,"n=%d k=%d\n",n,k);
  // enumerate all codewords with u_first-nonzero = 1 : enumerate for each leading position
  capL=1<<20; L=malloc(sizeof(cw)*capL); nL=0; int dmin=n+1; long hist[300]={0};
  for(int lead=0;lead<k;lead++){ vec cur=rows[lead]; int dg[64]; memset(dg,0,sizeof dg); long total=1; for(int i=lead+1;i<k;i++) total*=3;
    for(long s=0;s<total;s++){ if(s){ int j=lead+1; while(dg[j]==2){dg[j]=0;j++;} dg[j]++; vadd(&cur,&rows[j]); }
      int w=vwt(&cur); hist[w]++; if(w<dmin) dmin=w; if(w<=wmax){ if(nL>=capL){capL*=2;L=realloc(L,sizeof(cw)*capL);} for(int i=0;i<NW;i++) L[nL].s[i]=cur.P[i]|cur.N[i]; L[nL].w=w; nL++; } } }
  fprintf(stderr,"d=%d, stored %ld codewords of weight <= %d. A_w:",dmin,nL,wmax); for(int w=dmin;w<=wmax&&w<300;w++) fprintf(stderr," %d:%ld",w,hist[w]); fprintf(stderr,"\n");
  if(nS+nP==0) return 0;
  // inverted index: for each position, list of stored words whose support contains it
  int *cntpos=calloc(n,sizeof(int)); for(long q=0;q<nL;q++) for(int j=0;j<n;j++) if(L[q].s[j>>6]>>(j&63)&1) cntpos[j]++;
  int **inv=malloc(n*sizeof(int*)); for(int j=0;j<n;j++){ inv[j]=malloc(sizeof(int)*(cntpos[j]+1)); cntpos[j]=0; }
  for(long q=0;q<nL;q++) for(int j=0;j<n;j++) if(L[q].s[j>>6]>>(j&63)&1) inv[j][cntpos[j]++]=q;
  unsigned char *zs=malloc(nL), *zp=malloc(nL); int role[256];
  #define VIOL(q) ((zs[q]==0 && L[q].w - zp[q] < dt) ? (CNT?1:(dt - L[q].w + zp[q])) : 0)
  double T0=getenv("T0")?atof(getenv("T0")):2.0, TD=getenv("TD")?atof(getenv("TD")):0.99999, TMIN=getenv("TMIN")?atof(getenv("TMIN")):0.1; long LIT=getenv("LIT")?atol(getenv("LIT")):2000000; int CNT=getenv("CNT")?1:0; int bestv=1<<30; double tend=now()+secs; long it=0; int restarts=0;
  while(now()<tend){ restarts++;
    memset(role,0,sizeof role); int c=0; while(c<nS){int j=rnd()%n; if(!role[j]){role[j]=1;c++;}} c=0; while(c<nP){int j=rnd()%n; if(!role[j]){role[j]=2;c++;}}
    memset(zs,0,nL); memset(zp,0,nL); for(int j=0;j<n;j++){ if(role[j]==1) for(int t=0;t<cntpos[j];t++) zs[inv[j][t]]++; if(role[j]==2) for(int t=0;t<cntpos[j];t++) zp[inv[j][t]]++; }
    int cur=0; for(long q=0;q<nL;q++) cur+=VIOL(q);
    double T=T0; long localit=0;
    while(now()<tend && localit<LIT){ it++; localit++;
      int a,b; 
      if(nS>0 && nP>0 && rnd()%4==0){ // exchange S<->P roles
        do a=rnd()%n; while(role[a]!=1); do b=rnd()%n; while(role[b]!=2);
        int delta=0;
        for(int t=0;t<cntpos[a];t++){int q=inv[a][t]; delta-=VIOL(q); zs[q]--; zp[q]++; delta+=VIOL(q);}
        for(int t=0;t<cntpos[b];t++){int q=inv[b][t]; delta-=VIOL(q); zp[q]--; zs[q]++; delta+=VIOL(q);}
        if(delta<=0 || exp(-delta/T) > (rnd()%1000000)/1e6){ role[a]=2; role[b]=1; cur+=delta; }
        else { for(int t=0;t<cntpos[b];t++){int q=inv[b][t]; zs[q]--; zp[q]++;} for(int t=0;t<cntpos[a];t++){int q=inv[a][t]; zp[q]--; zs[q]++;} }
        goto post;
      }
      do a=rnd()%n; while(role[a]==0); do b=rnd()%n; while(role[b]!=0);
      int r=role[a]; unsigned char *z = (r==1)?zs:zp;
      // apply: remove a from role r, add b to role r; compute delta over affected words
      int delta=0;
      for(int t=0;t<cntpos[a];t++){ int q=inv[a][t]; int before=VIOL(q); z[q]--; int after=VIOL(q); delta+=after-before; }
      for(int t=0;t<cntpos[b];t++){ int q=inv[b][t]; int before=VIOL(q); z[q]++; int after=VIOL(q); delta+=after-before; }
      if(delta<=0 || exp(-delta/T) > (rnd()%1000000)/1e6){ role[b]=r; role[a]=0; cur+=delta; }
      else { for(int t=0;t<cntpos[b];t++) z[inv[b][t]]--; for(int t=0;t<cntpos[a];t++) z[inv[a][t]]++; }
      post: T*=TD; if(T<TMIN) T=TMIN;
      if(cur<bestv){ bestv=cur; fprintf(stderr,"  viol=%d it=%ld restart=%d\n",cur,it,restarts); }
      if(cur==0){ printf("FOUND S:"); for(int j=0;j<n;j++) if(role[j]==1) printf(" %d",j); printf(" P:"); for(int j=0;j<n;j++) if(role[j]==2) printf(" %d",j); printf("\n"); return 0; }
    }
  }
  printf("fail best viol=%d\n",bestv); return 1;
}
