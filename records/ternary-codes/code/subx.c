// find functionals h (on message space) nonzero on all codewords of weight < d2 ; prints count and best
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int n,k; int G[40][128];
int main(int c,char**v){ FILE*f=fopen(v[1],"r"); int d2=atoi(v[2]); char line[512]; k=0;
 while(fgets(line,512,f)){int L=strcspn(line,"\r\n"); if(!L)continue; n=L; for(int j=0;j<L;j++)G[k][j]=line[j]-'0'; k++;}
 // enumerate messages (first nonzero =1), keep those with weight<d2
 int cap=1<<22; uint8_t (*M)[40]=malloc((size_t)cap*40); long nm=0;
 int m[40]; long total=1; for(int i=0;i<k;i++) total*=3;
 int cw[128];
 for(long t=1;t<total;t++){ long x=t; int lead=-1; for(int i=0;i<k;i++){m[i]=x%3; x/=3;} for(int i=k-1;i>=0;i--) if(m[i]){lead=i;break;} if(m[lead]!=1) continue;
   int w=0; for(int j=0;j<n;j++){int s=0; for(int i=0;i<k;i++) s+=m[i]*G[i][j]; if(s%3) w++;} if(w<d2){ if(nm<cap){memcpy(M[nm],m,40); for(int i=0;i<k;i++)M[nm][i]=m[i];} nm++; } }
 fprintf(stderr,"low words %ld\n",nm);
 long found=0; int bestdepth=0; int h[40];
 for(long t=1;t<total;t++){ long x=t; int lead=-1; for(int i=0;i<k;i++){h[i]=x%3; x/=3;} for(int i=k-1;i>=0;i--) if(h[i]){lead=i;break;} if(h[lead]!=1) continue;
   long q; for(q=0;q<nm;q++){ int s=0; for(int i=0;i<k;i++) s+=h[i]*M[q][i]; if(s%3==0) break; }
   if(q>bestdepth) bestdepth=q; if(q==nm){found++; if(found<5){printf("h:"); for(int i=0;i<k;i++)printf("%d",h[i]); printf("\n");}} }
 printf("functionals found %ld  best prefix %d of %ld\n",found,bestdepth,nm); }
