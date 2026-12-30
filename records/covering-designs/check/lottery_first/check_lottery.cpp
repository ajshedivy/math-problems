// Exact lottery-design checker. usage: check_lottery FILE v k t m expected_blocks
// Valid iff every m-subset of 1..v meets some k-block in >= t points.
// A: from each block, mark every m-set that meets it in >= t points (rank bitmap), count unmarked.
// B: list t-sets inside blocks; for every m-set look for a listed t-subset. A and B must agree.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <fstream>
#include <sstream>
#include <iostream>
#include <set>
#include <algorithm>
#include <functional>
using namespace std; typedef unsigned long long U; typedef unsigned M;
U C[65][65]; int v,k,t,m;
int main(int a,char**b){ if(a<7)return 2; v=atoi(b[2]);k=atoi(b[3]);t=atoi(b[4]);m=atoi(b[5]);size_t want=atoll(b[6]);
 for(int i=0;i<65;i++){C[i][0]=1;for(int j=1;j<65;j++)C[i][j]=i?C[i-1][j-1]+C[i-1][j]:0;}
 ifstream f(b[1]); string l; vector<vector<int>> B; string err;
 while(getline(f,l)){istringstream s(l);vector<int>x;int p;while(s>>p)x.push_back(p); if(!s.eof()){err="unparsable line";} if(x.empty())continue; sort(x.begin(),x.end());
  if((int)x.size()!=k||unique(x.begin(),x.end())-x.begin()!=k)err="bad block size/repeat"; else if(x[0]<1||x.back()>v)err="point out of range"; B.push_back(x);}
 if(!f.eof()||B.empty())err="read problem"; if(B.size()!=want)err="block count "+to_string(B.size());
 if(!err.empty()){printf("INVALID %s\n",err.c_str());return 1;}
 set<vector<int>> D(B.begin(),B.end());
 // v up to 34 > 32 bits: use 64-bit masks throughout
 typedef U W; auto rk=[&](W s){U r=0;int i=1;while(s){int q=__builtin_ctzll(s);r+=C[q][i++];s&=s-1;}return r;};
 U N=C[v][m]; vector<bool> mark(N),T(C[v][t]);
 for(auto&x:B){ vector<int> in,out; vector<char> is(v+1); for(int p:x){in.push_back(p-1);is[p-1]=1;} for(int i=0;i<v;i++)if(!is[i])out.push_back(i);
  auto sub=[&](const vector<int>&p,int n){vector<W>r; function<void(int,int,W)> g=[&](int i,int left,W s){if(!left){r.push_back(s);return;}for(int j=i;j+left<=(int)p.size();j++)g(j+1,left-1,s|(W)1<<p[j]);}; if(n<=(int)p.size())g(0,n,0); return r;};
  for(W s:sub(in,t))T[rk(s)]=1;
  for(int i=t;i<=k&&i<=m;i++){auto I=sub(in,i),O=sub(out,m-i); for(W s:I)for(W o:O)mark[rk(s|o)]=1;}}
 U ua=0; for(U i=0;i<N;i++)ua+=!mark[i];
 U ub=0,seen=0; vector<int> c(m); for(int i=0;i<m;i++)c[i]=i;
 vector<vector<int>> idx; {function<void(int,vector<int>)> g=[&](int i,vector<int> s){if((int)s.size()==t){idx.push_back(s);return;}for(int j=i;j<m;j++){auto z=s;z.push_back(j);g(j+1,z);}};g(0,{});}
 for(;;){ seen++; bool ok=false; for(auto&s:idx){U r=0;for(int i=0;i<t;i++)r+=C[c[s[i]]][i+1]; if(T[r]){ok=true;break;}} ub+=!ok;
  int i=0; while(i<m-1&&c[i]+1==c[i+1]){c[i]=i;i++;} if(i==m-1&&c[i]+1==v)break; c[i]++; }
 if(ua!=ub||seen!=N){printf("METHODS DISAGREE %llu %llu\n",ua,ub);return 3;}
 printf("%s blocks=%zu distinct=%zu msets=%llu uncovered=%llu\n",ua?"INVALID":"VALID",B.size(),D.size(),N,ua); return ua!=0;}
