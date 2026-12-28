// Exact check, integers only. Units 1e-12. Every pair at squared distance >= 10^24, every centre inside the equilateral
// triangle (0,0),(S,0),(S/2,S*sqrt3/2): y>=0, 3x^2>=y^2, 3(S-x)^2>=y^2, 0<=x<=S. usage: exact FILE
#include <cstdio>
#include <vector>
#include <cstdint>
#include <algorithm>
typedef __int128 I; int main(int c,char**a){ const int64_t U=1000000000000LL; FILE*f=fopen(a[1],"rb"); int64_t h[2]; if(!f||fread(h,8,2,f)!=2)return 2;
 int64_t n=h[0],S=h[1]; std::vector<int64_t> p(2*n); if((int64_t)fread(p.data(),8,2*n,f)!=2*n||fgetc(f)!=EOF)return 2;
 for(int64_t i=0;i<n;i++){I x=p[2*i],y=p[2*i+1],z=(I)S-x; if(x<0||y<0||z<0||3*x*x<y*y||3*z*z<y*y){printf("FAIL wall at %ld\n",(long)i);return 1;}}
 int64_t G=S/U+2; std::vector<int64_t> st(G*G+1,0),id(n); auto cell=[&](int64_t i){return (p[2*i+1]/U)*G+p[2*i]/U;}; // cells of side exactly 1
 for(int64_t i=0;i<n;i++)st[cell(i)+1]++; for(int64_t k=0;k<G*G;k++)st[k+1]+=st[k]; {auto q=st; for(int64_t i=0;i<n;i++)id[q[cell(i)]++]=i;}
 I best=(I)1<<120; int64_t pairs=0; for(int64_t i=0;i<n;i++){int64_t X=p[2*i]/U,Y=p[2*i+1]/U; for(int64_t v=std::max<int64_t>(0,Y-1);v<=std::min(G-1,Y+1);v++)for(int64_t u=std::max<int64_t>(0,X-1);u<=std::min(G-1,X+1);u++)
  for(int64_t k=st[v*G+u];k<st[v*G+u+1];k++){int64_t j=id[k]; if(j<=i)continue; I dx=(I)p[2*i]-p[2*j],dy=(I)p[2*i+1]-p[2*j+1],d=dx*dx+dy*dy; pairs++; if(d<best)best=d;}}
 bool ok=best>=(I)U*U; printf("%s n=%ld S=%ld (side %.12f) pairs=%ld least squared distance - 1 = %.3e\n",ok?"PASS":"FAIL distance",(long)n,(long)S,S/1e12,(long)pairs,(double)(best-(I)U*U)/1e24); return !ok; }
