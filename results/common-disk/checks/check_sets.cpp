// Exact integer check for points near concentric circles.
// usage: rings n1 n2 k threads r:count1:count2 ...   (counts sum to k*n1 for B1 and k*n2 for B2)
// Points are integers near radius 10^6*r. In general position (tested exactly), each subset cut out by an
// open disk or half-plane is the inside of a circle through three points plus a subset of those three.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <omp.h>
typedef __int128 L; typedef long long ll; using namespace std;
int main(int c,char**v){int n1=atoi(v[1]),n2=atoi(v[2]),k=atoi(v[3]),th=atoi(v[4]);ll Q=1000000;mt19937 g(7);
 vector<ll>X,Y;auto put=[&](double r,double a){X.push_back(llround(Q*r*cos(a))+(ll)(g()%201)-100);Y.push_back(llround(Q*r*sin(a))+(ll)(g()%201)-100);};
 int N1=0;for(int w=0;w<2;w++){for(int i=5;i<c;i++){double r;int m[2];if(sscanf(v[i],"%lf:%d:%d",&r,&m[0],&m[1])!=3)return 2;for(int j=0;j<m[w];j++)put(r,2*M_PI*(j+.37*w+.21*i)/m[w]);}if(!w)N1=X.size();}
 int N=X.size(); if(N1!=k*n1||N-N1!=k*n2){printf("bad sizes %d %d\n",N1,N-N1);return 3;}
 long deg=0,hit=0,tot=0; int mn=1<<30,mx=-1;
 #pragma omp parallel for schedule(dynamic) reduction(+:deg,hit,tot) reduction(min:mn) reduction(max:mx) num_threads(th)
 for(int a=0;a<N;a++){vector<ll>dx(N),dy(N),S(N);for(int e=0;e<N;e++){dx[e]=X[e]-X[a];dy[e]=Y[e]-Y[a];S[e]=dx[e]*dx[e]+dy[e]*dy[e];}
  for(int b=a+1;b<N;b++)for(int d=b+1;d<N;d++){
   ll o=dx[b]*dy[d]-dy[b]*dx[d]; if(o==0){deg++;continue;}
   L p=(L)dy[b]*S[d]-(L)dy[d]*S[b], q=(L)dx[d]*S[b]-(L)dx[b]*S[d]; if(o<0){p=-p;q=-q;o=-o;}
   int i1=0,i2=0; // e is inside iff o*|e|^2 + p*ex + q*ey < 0
   for(int e=0;e<N;e++){L t=(L)o*S[e]+p*dx[e]+q*dy[e]; if(t<0){if(e<N1)i1++;else i2++;} else if(t==0&&e!=a&&e!=b&&e!=d)deg++;}
   int P[3]={a,b,d}; for(int u=0;u<8;u++){int j1=i1,j2=i2;for(int z=0;z<3;z++)if(u>>z&1){if(P[z]<N1)j1++;else j2++;} if(j1==n1){tot++;hit+=j2==n2;if(j2<mn)mn=j2;if(j2>mx)mx=j2;}}}}
 printf("k=%d n1=%d n2=%d |B1|=%d |B2|=%d degenerate=%ld patterns with n1 of B1: %ld ; of B2 they hold %d to %d ; exactly n2: %ld\n",k,n1,n2,N1,N-N1,deg,tot,mn,mx,hit);}
