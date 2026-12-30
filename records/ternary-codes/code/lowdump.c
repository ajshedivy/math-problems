#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
// ternary weight distribution, bitsliced P/N masks, n<=128 via two u64
typedef struct{uint64_t p[2],q[2];}V;
static inline void add(V*a,const V*b,int c){ // a += c*b
  for(int i=0;i<2;i++){uint64_t bp=c==1?b->p[i]:b->q[i], bq=c==1?b->q[i]:b->p[i];
   uint64_t ap=a->p[i],aq=a->q[i];
   // GF3 add: values 1=(p),2=(q)
   uint64_t np=(ap&~bp&~bq)|(~ap&~aq&bp)|(aq&bq);
   uint64_t nq=(aq&~bp&~bq)|(~ap&~aq&bq)|(ap&bp);
   a->p[i]=np;a->q[i]=nq;}}
int main(int c,char**v){FILE*f=fopen(v[1],"r");char line[512];V g[40];int k=0,n=0;
 while(fgets(line,512,f)){int L=strcspn(line,"\r\n");if(!L)continue;n=L;memset(&g[k],0,sizeof(V));
  for(int j=0;j<L;j++){int x=line[j]-'0';if(x==1)g[k].p[j/64]|=1ULL<<(j%64);if(x==2)g[k].q[j/64]|=1ULL<<(j%64);}k++;}
 long long A[200]={0}; int wmax=atoi(v[2]); FILE*o=fopen(v[3],"w"); V cur; memset(&cur,0,sizeof cur);
 // enumerate with first nonzero coordinate =1 (projective) via ternary Gray code over k digits
 int dig[40]={0}; uint64_t total=1; for(int i=0;i<k;i++)total*=3;
 for(uint64_t t=1;t<total;t++){ // ternary reflected gray: find lowest digit to change
   uint64_t x=t;int i=0; while(x%3==0){x/=3;i++;}
   // increment digit i cyclically (non-reflected modular gray)
   dig[i]=(dig[i]+1)%3; add(&cur,&g[i],1);
   int w=__builtin_popcountll(cur.p[0]|cur.q[0])+__builtin_popcountll(cur.p[1]|cur.q[1]); A[w]++; if(w<=wmax && (dig[k-1]==1 || 1)) fprintf(o,"%d %016llx %016llx\n",w,(unsigned long long)(cur.p[0]|cur.q[0]),(unsigned long long)(cur.p[1]|cur.q[1]));}
 printf("n=%d k=%d\n",n,k); for(int w=0;w<=n;w++)if(A[w])printf("%d %lld\n",w,A[w]/2);}
