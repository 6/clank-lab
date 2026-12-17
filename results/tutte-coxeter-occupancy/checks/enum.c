/* Count all labelled legal (F,E): E = set of leaf-leaf chords on the depth-3
   cubic tree (22 vertices), chord degree <=2 per leaf, girth >= 7 after adding;
   F any superset of endpoints(E). Girth checked by BFS (distance >= 6). */
#include <stdio.h>
#include <string.h>
int adj[22][6], deg[22];
int P[66][2], np = 0;
long long nsets = 0, nobj = 0, bysize[30];
static void addE(int a,int b){adj[a][deg[a]++]=b;adj[b][deg[b]++]=a;}
static void delE(int a,int b){deg[a]--;deg[b]--;}
static int dist(int s,int t){int d[22],q[22],h=0,tl=0;for(int i=0;i<22;i++)d[i]=-1;d[s]=0;q[tl++]=s;
 while(h<tl){int u=q[h++];if(u==t)return d[u];for(int k=0;k<deg[u];k++){int w=adj[u][k];if(d[w]<0){d[w]=d[u]+1;q[tl++]=w;}}}return 99;}
/* vertices: 0 root, 1..3 children, 4..9 grandchildren, 10..21 leaves; leaf i -> vertex 10+i */
static void dfs(int start,int ends,int size){
  nsets++; bysize[size]++;
  int free_=12-__builtin_popcount(ends); nobj += 1LL<<free_;
  for(int k=start;k<np;k++){int a=10+P[k][0],b=10+P[k][1];
    if(deg[a]>=3||deg[b]>=3) continue;
    if(dist(a,b)<6) continue;
    addE(a,b); dfs(k+1, ends|(1<<P[k][0])|(1<<P[k][1]), size+1); delE(a,b);}
}
int main(void){memset(deg,0,sizeof deg);
  for(int c=1;c<=3;c++)addE(0,c);
  for(int g=4;g<=9;g++)addE(1+(g-4)/2,g);
  for(int l=0;l<12;l++)addE(4+l/2,10+l);
  for(int i=0;i<12;i++)for(int j=i+1;j<12;j++){P[np][0]=i;P[np][1]=j;np++;}  /* all 66 pairs; girth test excludes same-arm */
  dfs(0,0,0);
  if (nsets != 1395041) return 1;
  printf("%lld\n", nobj);
  return 0;
}
