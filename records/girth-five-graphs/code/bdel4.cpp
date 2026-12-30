// choose per-block kept subsets in the biaffine plane of prime order q maximizing incidences
// bdel q A B n seed iters out : A point blocks, B line blocks, total n kept, sizes near equal; moves: swap kept/deleted within block or move deficit between blocks (max defect dmax)
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){int q=atoi(v[1]),A=atoi(v[2]),B=atoi(v[3]),n=atoi(v[4]);mt19937_64 r(atoi(v[5]));long it=atol(v[6]);double V10=c>8?atof(v[8]):14.3,V11=c>9?atof(v[9]):15.4;
 int M=(A+B)*q;vector<vector<int>> nb(M);
 {ifstream g(string("biaf_")+v[1]+".txt");int p,l;while(g>>p>>l)if(p<A*q&&l-q*q<B*q){l=l-q*q+A*q;nb[p].push_back(l);nb[l].push_back(p);}}
 vector<char> k(M,1);vector<int> sz(A+B,q);int D=M-n;
 for(int i=0;i<D;i++){int bl=i%(A+B);int u;do u=bl*q+r()%q;while(!k[u]);k[u]=0;sz[bl]--;}
 vector<int> dg(M,0);long I=0;for(int u=0;u<M;u++)for(int w:nb[u])if(k[w])dg[u]++;for(int u=0;u<A*q;u++)if(k[u])I+=dg[u];
 double ex[]={0,0,1,2,3,5,6,8,10,12,15,16,17,19};ex[q]=V10;ex[q-1]=V11;double S=I;for(int s:sz)S+=ex[s];
 double best=0;vector<char> bk=k;
 for(long t=0;t<it;t++){double T=1.2*pow(0.12/1.2,(double)t/it);
  int u=r()%M,w;if(!k[u])continue; if(r()%4){w=u/q*q+r()%q;}else w=r()%M; if(k[w])continue;
  int bu=u/q,bw=w/q;double de=0;if(bu!=bw){de=ex[sz[bu]-1]-ex[sz[bu]]+ex[sz[bw]+1]-ex[sz[bw]];}
  int adj=0;for(int z:nb[u])if(z==w)adj=1;
  de+=dg[w]-adj-dg[u];
  if(de>=0||exp(de/T)*4294967296.0>(double)(r()>>32)){k[u]=0;k[w]=1;sz[bu]--;sz[bw]++;for(int z:nb[u])dg[z]--;for(int z:nb[w])dg[z]++;S+=de;if(S>best){best=S;bk=k;}}}
 vector<int> id(M,-1);int j=0;for(int u=0;u<M;u++)if(bk[u])id[u]=j++;ofstream f(v[7]);int e=0;for(int u=0;u<A*q;u++)if(bk[u])for(int w:nb[u])if(bk[w]){f<<id[u]<<" "<<id[w]<<"\n";e++;}
 printf("%s q%d A%d B%d n%d cross %d proxy %.1f sizes",v[7],q,A,B,j,e,best);for(int b=0;b<A+B;b++){int s=0;for(int i=0;i<q;i++)s+=bk[b*q+i];printf(" %d",s);}puts("");}
