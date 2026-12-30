/* Independent exhaustive minimum-distance checker for linear codes over GF(3).
   Input: generator matrix, one row per line, digits 0/1/2.
   Method: Gaussian elimination to get rank; then split the k rows into halves A,B,
   tabulate all 3^|A| and 3^|B| combinations, and add every pair (all 3^k codewords).
   Prints n, rank, full weight distribution, minimum distance. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 256
#define MAXK 20
int n=0,k=0; unsigned char G[MAXK][MAXN];
static int rank3(void){unsigned char M[MAXK][MAXN];memcpy(M,G,sizeof M);int r=0;
 for(int c=0;c<n&&r<k;c++){int p=-1;for(int i=r;i<k;i++)if(M[i][c]){p=i;break;}if(p<0)continue;
  unsigned char t[MAXN];memcpy(t,M[p],MAXN);memcpy(M[p],M[r],MAXN);memcpy(M[r],t,MAXN);
  int inv=M[r][c]; /* inverse of 1 is 1, of 2 is 2 */
  for(int j=0;j<n;j++)M[r][j]=(M[r][j]*inv)%3;
  for(int i=0;i<k;i++)if(i!=r&&M[i][c]){int f=M[i][c];for(int j=0;j<n;j++)M[i][j]=(M[i][j]+3*3-f*M[r][j])%3;}
  r++;}return r;}
static unsigned char *table(int lo,int hi,long *cnt){int m=hi-lo;long N=1;for(int i=0;i<m;i++)N*=3;*cnt=N;
 unsigned char *T=calloc(N*n,1);
 for(long x=0;x<N;x++){long y=x;unsigned char *v=T+x*n;for(int i=0;i<m;i++){int c=y%3;y/=3;
   if(c)for(int j=0;j<n;j++)v[j]=(v[j]+c*G[lo+i][j])%3;}}return T;}
int main(int argc,char**argv){FILE*f=fopen(argv[1],"r");char line[4096];
 while(fgets(line,sizeof line,f)){int len=0;for(char*p=line;*p;p++){if(*p>='0'&&*p<='2')G[k][len++]=*p-'0';else if(*p>' '){fprintf(stderr,"bad char %c\n",*p);return 1;}}
  if(!len)continue;if(n&&len!=n){fprintf(stderr,"ragged\n");return 1;}n=len;k++;}
 int r=rank3();printf("n=%d rows=%d rank=%d\n",n,k,r);
 int h=k/2;long NA,NB;unsigned char*A=table(0,h,&NA),*B=table(h,k,&NB);
 long long W[MAXN+1];memset(W,0,sizeof W);
 for(long a=0;a<NA;a++){unsigned char*va=A+a*n;for(long b=0;b<NB;b++){unsigned char*vb=B+b*n;int w=0;
   for(int j=0;j<n;j++){int s=va[j]+vb[j];w+=(s!=0&&s!=3);}W[w]++;}}
 int d=-1;for(int w=1;w<=n;w++)if(W[w]){d=w;break;}
 printf("weight distribution:");for(int w=0;w<=n;w++)if(W[w])printf(" %d:%lld",w,W[w]);
 printf("\nmin distance=%d (A_d=%lld)\n",d,d>0?W[d]:0);return 0;}
