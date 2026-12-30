// independent: explicit adjacency list for r=5 (18 vertices), direct check; K4-minor test via treewidth-2 elimination on bitmasks
#include <cstdio>
#include <vector>
int main(){ // hubs 0..5; k=9
 int E[][2]={{0,1},{2,3},{4,5}, {0,6},{6,1},{2,7},{7,3},{4,8},{8,5},
 {1,9},{9,2},{1,10},{10,2},{1,11},{11,2},{3,12},{12,4},{3,13},{13,4},{3,14},{14,4},{5,15},{15,0},{5,16},{16,0},{5,17},{17,0}};
 int c[18]={1,2, 7,8, 4,5, 3,9,6, 4,5,6, 1,2,3, 7,8,9};
 unsigned A[18]={0}; for(auto&e:E){A[e[0]]|=1u<<e[1];A[e[1]]|=1u<<e[0];}
 auto good=[&](){for(int v=0;v<18;v++){unsigned s=0;for(int w=0;w<18;w++)if(A[v]>>w&1)s|=1u<<c[w]; if(s>>c[v]&1)return false; int d=__builtin_popcount(A[v]); if(__builtin_popcount(s)<(d<5?d:5))return false;}return true;};
 printf("valid %d\n",good()); int mv=0,t=0; for(int v=0;v<18;v++){int o=c[v];for(int x=1;x<=9;x++)if(x!=o){c[v]=x;t++;mv+=good();}c[v]=o;}
 printf("tried %d legal %d\n",t,mv);
 unsigned B[18],L=(1u<<18)-1;for(int i=0;i<18;i++)B[i]=A[i];
 while(L){int f=0;for(int v=0;v<18&&!f;v++)if(L>>v&1&&__builtin_popcount(B[v])<=2){f=1;L&=~(1u<<v);for(int w=0;w<18;w++)if(B[v]>>w&1){B[w]|=B[v];B[w]&=~((1u<<w)|(1u<<v));}} if(!f){puts("tw>2");return 1;}}
 puts("treewidth<=2");}
