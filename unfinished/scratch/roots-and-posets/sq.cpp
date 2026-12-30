// q_G(y)=h*(-y)/(1+y)^D for symmetric edge polytopes; search for |q|>1 on 0<y<1
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; mt19937 R;
struct Gr{int n;vector<pair<int,int>>e;};
bool conn(const Gr&g){vector<int>p(g.n);iota(p.begin(),p.end(),0);function<int(int)>f=[&](int x){return p[x]==x?x:p[x]=f(p[x]);};int c=g.n;for(auto&e:g.e){int a=f(e.first),b=f(e.second);if(a!=b)p[a]=b,c--;}return c==1;}
vector<double> hstar(const Gr&g){int D=g.n-1,H=D/2;vector<U>st;for(auto&e:g.e){U a=(1ull<<(4*e.first))-(1ull<<(4*e.second));st.push_back(a);st.push_back(-a);}
 U z=0;for(int i=0;i<16;i++)z|=8ull<<(4*i);
 vector<vector<U>>L={{z}};vector<double>E={1};for(int t=1;t<=H;t++){vector<U>nx;nx.reserve(L.back().size()*8);for(U x:L.back())for(U s:st)nx.push_back(x+s);sort(nx.begin(),nx.end());nx.erase(unique(nx.begin(),nx.end()),nx.end());
   vector<U>o;auto rm=[&](vector<U>&v){o.clear();set_difference(nx.begin(),nx.end(),v.begin(),v.end(),back_inserter(o));nx=o;};rm(L.back());if(t>1)rm(L[t-2]);L.push_back(nx);E.push_back(E.back()+nx.size());}
 vector<double>h(D+1);for(int j=0;j<=H;j++){double b=1;for(int i=0;i<=j;i++){h[j]+=(i%2?-1:1)*b*E[j-i];b=b*(D+1-i)/(i+1);}h[D-j]=h[j];}return h;}
double sup(const vector<double>&h,double&ya,bool even){int D=h.size()-1;double m=0;for(int i=2;i<=200;i++){double y=i/200.;double v=0,p=1;for(int j=0;j<=D;j++){v+=h[j]*p;p*=-y;}v/=pow(1+y,D);if(y*2*D<0.5)continue;if(fabs(v)>m)m=fabs(v),ya=y;}return m;}
int main(int c,char**v){int n=atoi(v[1]);double T=atof(v[2]);R.seed(atoi(v[3]));auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 double gb=0;long it=0;while(el()<T){Gr g;g.n=n;set<pair<int,int>>S;double p=0.15+(R()%80)/100.;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if((R()%1000)/1000.<p)S.insert({i,j});g.e.assign(S.begin(),S.end());if(!conn(g))continue;double ya=0;double cur=sup(hstar(g),ya,0);int st=0;
  while(st<60&&el()<T){auto S2=S;int k=1+R()%3;while(k--){int i=R()%n,j=R()%n;if(i==j)continue;if(i>j)swap(i,j);if(!S2.erase({i,j}))S2.insert({i,j});}Gr g2;g2.n=n;g2.e.assign(S2.begin(),S2.end());if(!conn(g2)){st++;continue;}double y2=0;double x=sup(hstar(g2),y2,0);it++;if(x>=cur){if(x>cur+1e-12)st=0;cur=x;S=S2;ya=y2;}st++;
   if(cur>gb+1e-9){gb=cur;printf("n=%d sup=%.5f y=%.3f m=%zu:",n,gb,ya,S.size());for(auto&e:S)printf(" %d-%d",e.first,e.second);puts("");fflush(stdout);if(gb>1.0001&&0)return 0;}}}
 printf("n=%d it=%ld best %.5f\n",n,it,gb);}
