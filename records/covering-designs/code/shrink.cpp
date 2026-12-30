// (v,6,5,6) covers only. shrink v in out p : delete point p, refill, prune redundant blocks -> cover on v-1 points. p=0: prune only
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u64;typedef array<int,6> Bl;
u64 C[70][8];int v;static u64 rk(Bl b){sort(b.begin(),b.end());u64 r=0;for(int i=0;i<6;i++)r+=C[b[i]][i+1];return r;}
vector<unsigned short> cv;
template<class F>void nb(const Bl&b,F f){f(rk(b));bool in[70]={};for(int x:b)in[x]=1;for(int i=0;i<6;i++)for(int y=0;y<v;y++)if(!in[y]){Bl c=b;c[i]=y;f(rk(c));}}
int main(int c,char**a){int V=atoi(a[1]),p=atoi(a[4])-1;v=p>=0?V-1:V;for(int n=0;n<70;n++){C[n][0]=1;for(int r=1;r<8;r++)C[n][r]=n?C[n-1][r-1]+C[n-1][r]:0;}
 ifstream f(a[2]);vector<Bl> B;set<array<int,5>> Q;int x;Bl b;int n=0;while(f>>x){b[n++]=x-1;if(n==6){n=0;if(p<0){B.push_back(b);continue;}bool h=false;array<int,5> q;int m=0;for(int y:b)if(y==p)h=true;else if(m<5||true){int z=y>p?y-1:y;if(m<5)q[m]=z;b[m<6?m:5]=z;m++;}if(!h)B.push_back(b);else{sort(q.begin(),q.end());Q.insert(q);}}}
 cv.assign(C[v][6],0);for(auto&b:B)nb(b,[&](u64 r){cv[r]++;});vector<array<int,5>> q(Q.begin(),Q.end());mt19937 g(1);shuffle(q.begin(),q.end(),g);long dropped=0;
 for(auto&s:q){bool in[70]={};for(int y:s)in[y]=1;int bad=0;Bl t;copy(s.begin(),s.end(),t.begin());for(int y=0;y<v;y++)if(!in[y]){t[5]=y;if(!cv[rk(t)])bad++;}if(!bad){dropped++;continue;}
  int by=-1,bg=-1;for(int y=0;y<v;y++)if(!in[y]){t[5]=y;int G=0;nb(t,[&](u64 r){G+=!cv[r];});if(G>bg){bg=G;by=y;}}t[5]=by;B.push_back(t);nb(t,[&](u64 r){cv[r]++;});}
 size_t before=B.size();for(int pass=0;pass<1;pass++){shuffle(B.begin(),B.end(),g);for(size_t i=0;i<B.size();){bool red=true;nb(B[i],[&](u64 r){if(cv[r]<2)red=false;});if(red){nb(B[i],[&](u64 r){cv[r]--;});B[i]=B.back();B.pop_back();}else i++;}}
 long un=0;for(auto z:cv)un+=!z;printf("v=%d blocks %zu (before prune %zu, dropped %ld) uncovered %ld\n",v,B.size(),before,dropped,un);
 ofstream o(a[3]);for(auto&b:B){sort(b.begin(),b.end());for(int y:b)o<<y+1<<' ';o<<'\n';}}
