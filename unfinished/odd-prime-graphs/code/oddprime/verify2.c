// independent check: for each label value, find vertex; for each odd prime r, vertices with r | label must be pairwise non-coprime
#include <stdio.h>
#include <stdlib.h>
static int g(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
int main(int c,char**v){FILE*f=fopen(v[1],"r");int n,cnt=0,bad=0,mx=0;static int L[20000],pos[40000],buf[20000];
 while(fscanf(f,"%d",&n)==1){for(int i=1;i<=n;i++)fscanf(f,"%d",&L[i]);
  for(int x=0;x<2*n+2;x++)pos[x]=0;
  for(int i=1;i<=n;i++){ if(L[i]<1||L[i]>2*n-1||L[i]%2==0||pos[L[i]]){bad++;printf("bad label n=%d\n",n);} pos[L[i]]=i;}
  for(int r=3;r<2*n;r+=2){int pr=1; for(int d=3;d*d<=r;d+=2) if(r%d==0){pr=0;break;} if(!pr) continue;
   int k=0; for(int x=r;x<2*n;x+=2*r) buf[k++]=pos[x];
   for(int a=0;a<k;a++)for(int b=a+1;b<k;b++) if(g(buf[a],buf[b])==1){bad++;printf("bad n=%d r=%d\n",n,r);} }
  cnt++; if(n>mx)mx=n;}
 printf("checked %d orders up to %d, bad %d\n",cnt,mx,bad);}
