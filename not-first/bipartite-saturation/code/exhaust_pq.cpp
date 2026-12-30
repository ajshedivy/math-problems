// exhaustive check of Theorem 2: p x q graphs, q rows (sorted) of p bits. wider definition (new copies) and the K_{s,t}-free one
#include <cstdio>
#include <algorithm>
using namespace std; int p,q,s,t,r[8],c[8],b1,b2;
static void cols(){for(int j=0;j<p;j++){c[j]=0;for(int i=0;i<q;i++)if(r[i]>>j&1)c[j]|=1<<i;}}
static int com(const int*a,int n,int S,int x){for(int i=0;i<n;i++)if(S>>i&1)x&=a[i];return __builtin_popcount(x);}
static bool nc(){for(int a=0;a<q;a++)for(int b=0;b<p;b++)if(!(r[a]>>b&1)){bool ok=false;
 for(int S=0;S<1<<q&&!ok;S++)if(__builtin_popcount(S)==s-1&&(S&~c[b])==0&&com(r,q,S,r[a])>=t-1)ok=true;
 for(int S=0;S<1<<p&&!ok;S++)if(__builtin_popcount(S)==s-1&&(S&~r[a])==0&&com(c,p,S,c[b])>=t-1)ok=true; if(!ok)return false;}return true;}
static bool fr(){for(int S=0;S<1<<q;S++)if(__builtin_popcount(S)==s&&com(r,q,S,(1<<p)-1)>=t)return false;for(int S=0;S<1<<p;S++)if(__builtin_popcount(S)==s&&com(c,p,S,(1<<q)-1)>=t)return false;return true;}
static void rec(int i,int e){if(e>=b2)return;if(i==q){cols();if(nc()){b1=min(b1,e);if(fr())b2=min(b2,e);}return;}for(int x=i?r[i-1]:0;x<1<<p;x++){r[i]=x;rec(i+1,e+__builtin_popcount(x));}}
int main(){int ok=0,bad=0;for(p=1;p<=5;p++)for(q=p+1;q<=7&&p*q<=28;q++)for(t=1;t<=q;t++)for(s=1;s<=t&&s-1<=p;s++){b1=b2=99;rec(0,0);int m=s+t-2,D=q-p,f=D<=t-s?m*p-(m-D)*(m-D)/4:(t-1)*(p-s+1)+(s-1)*q;
 // range of the construction
 int v=D<=t-s?(m-D)/2:s-1; bool range=p-v>=(D<=t-s?t-s:0)&&p>=v&&(q-(D<=t-s?v+D:v))>=t-s; bool eq=b1==f&&b2==f; if(eq)ok++;else if(range||b1<f){bad++;printf("MISMATCH p%d q%d s%d t%d: %d %d f=%d\n",p,q,s,t,b1,b2,f);}else printf("p%d q%d s%d t%d min %d,%d f=%d (p too small)\n",p,q,s,t,b1,b2,f);}
 printf("equal %d, mismatches %d\n",ok,bad);}
