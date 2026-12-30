// search planar C5-critical graphs as subdivided kernels; report those with 7e < 9v-6
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int K,M,T; int eu[64],ev[64],dbl[64]; int L[64]; int need;
int mask[4]; // allowed differences bitmask over Z5 for L=1,2,3 ; and dbl -> {±2}
int adjn[16][64],adjk[16]; int skip;
int col[16]; long tests=0,hits=0,found=0;
static int allowed(int j){ if(j==skip) return 31; if(dbl[j]) { if(skip==-2-j) return mask[3]; if(skip==-100-j) return mask[2]; return (1<<2)|(1<<3);} return mask[L[j]];}
int order[16];
int bt(int idx){ if(idx==K) return 1; int v=order[idx];
  int okc=31; for(int a=0;a<adjk[v];a++){int j=adjn[v][a]; int w=eu[j]==v?ev[j]:eu[j]; if(col[w]<0) continue; int am=allowed(j); int s=0; for(int c=0;c<5;c++){ if(am>>(( c-col[w]+5)%5)&1) s|=1<<c;} okc&=s; if(!okc) return 0;}
  if(idx==0) okc&=1;
  for(int c=0;c<5;c++) if(okc>>c&1){col[v]=c; if(bt(idx+1)) {col[v]=-1;return 1;} col[v]=-1;}
  return 0;}
int colorable(){ for(int i=0;i<K;i++) col[i]=-1; tests++; return bt(0);}
int cnt1;
void check(){ // full assignment
  int S=0; for(int j=0;j<M;j++) S+= dbl[j]?5:L[j]; // dbl pair counts as two paths lengths 2+3
  if(S<need) return;
  // triangles of L=1 simple edges
  if(colorable()) return;
  hits++;
  for(int j=0;j<M;j++){ if(dbl[j]){ skip=-2-j; if(!colorable()){skip=-1;return;} skip=-100-j; if(!colorable()){skip=-1;return;} skip=-1;}
     else { skip=j; if(!colorable()){skip=-1;return;} skip=-1; } }
  found++; int e=S, v=S-T; printf("CRIT k=%d paths=%d t=%d v=%d e=%d 7e=%d 9v-6=%d %s :", K, M, T, v, e, 7*e, 9*v-6, 7*e<9*v-6?"COUNTEREXAMPLE":"");
  for(int j=0;j<M;j++) printf(" %d-%d:%s", eu[j],ev[j], dbl[j]?"23":(L[j]==1?"1":L[j]==2?"2":"3")); printf("\n"); fflush(stdout);
}
int maxrest[65];
void rec(int j,int S){ if(j==M){check();return;} if(S+maxrest[j]<need) return;
  if(dbl[j]){ rec(j+1,S+5); return;}
  for(int l=3;l>=1;l--){ L[j]=l; if(l==1){ // avoid triangle of 1-edges with earlier edges
      int bad=0; for(int a=0;a<j&&!bad;a++) if(!dbl[a]&&L[a]==1) for(int b=0;b<j&&!bad;b++) if(b!=a&&!dbl[b]&&L[b]==1){
        int x[6]={eu[j],ev[j],eu[a],ev[a],eu[b],ev[b]}; // check triangle: three edges forming cycle on 3 vertices
        int vs[6],nv=0; for(int q=0;q<6;q++){int f=0; for(int r=0;r<nv;r++) if(vs[r]==x[q]) f=1; if(!f) vs[nv++]=x[q];}
        if(nv==3) bad=1; }
      if(bad) continue; }
    rec(j+1,S+l);}
}
int main(int argc,char**argv){ mask[1]=(1<<1)|(1<<4); mask[2]=1|(1<<2)|(1<<3); mask[3]=30;
  int nv,ne; long kern=0;
  while(scanf("%d %d",&nv,&ne)==2){ K=nv; M=0; int deg[16]={0}; int tot=0;
    for(int i=0;i<ne;i++){int a,b,m; scanf("%d %d %d",&a,&b,&m); eu[M]=a;ev[M]=b;dbl[M]=(m==2); M++; deg[a]+=m;deg[b]+=m; tot+=m;}
    int ok=1; for(int i=0;i<K;i++) if(deg[i]<3) ok=0; if(!ok) continue;
    T=tot-K; need=(9*T+7+1)/2; if(argc>1) need=atoi(argv[1])>0? (9*T+6+1)/2 - (atoi(argv[1])-1) : need; // strict: 2*sumL > 9T+6
    kern++;
    for(int i=0;i<K;i++)adjk[i]=0; for(int j=0;j<M;j++){adjn[eu[j]][adjk[eu[j]]++]=j; adjn[ev[j]][adjk[ev[j]]++]=j;}
    // BFS order
    int seen[16]={0}; int h=0,tl=0; order[tl++]=0; seen[0]=1; while(h<tl){int v=order[h++]; for(int a=0;a<adjk[v];a++){int j=adjn[v][a]; int w=eu[j]==v?ev[j]:eu[j]; if(!seen[w]){seen[w]=1;order[tl++]=w;}}}
    maxrest[M]=0; for(int j=M-1;j>=0;j--) maxrest[j]=maxrest[j+1]+(dbl[j]?5:3);
    skip=-1; rec(0,0);
  }
  fprintf(stderr,"kernels %ld tests %ld noncol %ld critical %ld\n",kern,tests,hits,found);
}
