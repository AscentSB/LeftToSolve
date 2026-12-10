// Enumerate extremal K4^(3)-free 3-graphs on n<=9 vertices up to isomorphism, by vertex extension,
// then compute, for each extremal 9-vertex family, the max size of a link graph whose triangles avoid it.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static int tid[10][10][10];   // triple index for a<b<c
static int pid[10][10];       // pair index a<b
static int NT=0;
static u128 B(int i){ return ((u128)1)<<i; }
static int T(int a,int b,int c){ int x[3]={a,b,c}; for(int i=0;i<3;i++)for(int j=i+1;j<3;j++) if(x[j]<x[i]){int t=x[i];x[i]=x[j];x[j]=t;} return tid[x[0]][x[1]][x[2]]; }
static int popc(u128 x){ return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64)); }
static int k4free(u128 g,int n){ for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++){
  if((g>>T(a,b,c)&1)&&(g>>T(a,b,d)&1)&&(g>>T(a,c,d)&1)&&(g>>T(b,c,d)&1)) return 0;} return 1; }
// canonical form: min over permutations of n (n<=9) of relabelled mask; brute force with degree-sorted pruning
static int N; static u128 G; static u128 best; static int perm[10], used[10];
static int degs[10];
static u128 relabel(u128 g,int n,int*p){ u128 r=0; for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++) if(g>>T(a,b,c)&1) r|=B(T(p[a],p[b],p[c])); return r; }
static void rec(int k){ if(k==N){ u128 r=relabel(G,N,perm); if(r<best) best=r; return; }
  for(int v=0;v<N;v++) if(!used[v]){ // new label k goes to vertex v; require degrees nondecreasing in label order (invariant pruning)
    if(k>0){ int prev=-1; for(int u=0;u<N;u++) if(used[u]&&perm[u]==k-1) prev=u; if(degs[v]<degs[prev]) continue; }
    used[v]=1; perm[v]=k; rec(k+1); used[v]=0; } }
static u128 canon(u128 g,int n){ N=n; G=g; best=~(u128)0; memset(used,0,sizeof used);
  for(int v=0;v<n;v++){ degs[v]=0; for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) if(a!=v&&b!=v&&(g>>T(v,a,b)&1)) degs[v]++; }
  rec(0); return best; }
#define MAXF 200000
static u128 lev[11][MAXF]; static int cnt[11];
static int addu(int n,u128 c){ for(int i=0;i<cnt[n];i++) if(lev[n][i]==c) return 0; lev[n][cnt[n]++]=c; return 1; }

static u128 l53[MAXF]; static int c53=0;
static u128 l75[MAXF]; static int c75=0;
static int addto(u128*L,int*c,u128 x){ for(int i=0;i<*c;i++) if(L[i]==x) return 0; L[(*c)++]=x; return 1; }
// backtracking over links: pairs of [0,n-1) for new vertex n-1, exact size d, triangle-avoiding wrt g
static int NP, PA[64], PB[64], NV, D; static u128 BASE; static int LK[11][11];
static long sols=0;
static void blink(int j,int size, void (*cb)(u128)){
  if(size==D){ u128 h=BASE; for(int a=0;a<NV-1;a++)for(int b=a+1;b<NV-1;b++) if(LK[a][b]) h|=B(T(a,b,NV-1)); cb(h); return; }
  if(j==NP || size+(NP-j)<D) return;
  int a=PA[j],b=PB[j],ok=1; for(int c=0;c<NV-1&&ok;c++) if(c!=a&&c!=b&&LK[a][c]&&LK[b][c]&&(BASE>>T(a,b,c)&1)) ok=0;
  if(ok){ LK[a][b]=LK[b][a]=1; blink(j+1,size+1,cb); LK[a][b]=LK[b][a]=0; }
  blink(j+1,size,cb); }
static void cb53(u128 h){ sols++; addto(l53,&c53,canon(h,9)); }
static void cb75(u128 h){ sols++; addto(l75,&c75,canon(h,10)); }
static void setup(int n,u128 g,int d){ NV=n; D=d; BASE=g; NP=0; memset(LK,0,sizeof LK);
  for(int a=0;a<n-1;a++)for(int b=a+1;b<n-1;b++){PA[NP]=a;PB[NP]=b;NP++;} }
int main(){
  for(int a=0;a<10;a++)for(int b=a+1;b<10;b++)for(int c=b+1;c<10;c++) tid[a][b][c]=NT++;
  // note: indices for vertices<n are not contiguous by n, fine since masks only use triples inside [n].
  int ex[11]={0,0,0,1,3,7,14,23,36,54,0};
  // level 4: all 3-subsets of the 4 triples
  for(int m=0;m<16;m++){ u128 g=0; int k=0; for(int i=0;i<4;i++) if(m>>i&1){ int q[4][3]={{0,1,2},{0,1,3},{0,2,3},{1,2,3}}; g|=B(T(q[i][0],q[i][1],q[i][2])); k++; }
    if(k==3) addu(4,canon(g,4)); }
  printf("n=4: %d\n",cnt[4]);
  for(int n=5;n<=9;n++){
    int d=ex[n]-ex[n-1]; // the new vertex (label n-1) has degree d
    int np=(n-1)*(n-2)/2; int pa[64],pb[64],k=0; for(int a=0;a<n-1;a++)for(int b=a+1;b<n-1;b++){pa[k]=a;pb[k]=b;k++;}
    for(int i=0;i<cnt[n-1];i++){ u128 g=lev[n-1][i];
      // iterate subsets of size d of np pairs (gosper)
      uint64_t s=(1ULL<<d)-1; while(s < (1ULL<<np)){
        u128 h=g; for(int j=0;j<np;j++) if(s>>j&1) h|=B(T(pa[j],pb[j],n-1));
        // K4 check only those containing n-1
        int ok=1; for(int a=0;a<n-1&&ok;a++)for(int b=a+1;b<n-1&&ok;b++)for(int c=b+1;c<n-1&&ok;c++)
          if((h>>T(a,b,c)&1)&&(h>>T(a,b,n-1)&1)&&(h>>T(a,c,n-1)&1)&&(h>>T(b,c,n-1)&1)) ok=0;
        if(ok) addu(n,canon(h,n));
        uint64_t c=s&-s, r=s+c; s=(((r^s)>>2)/c)|r; }
    }
    printf("n=%d: %d extremal families (ex=%d)\n",n,cnt[n],ex[n]); fflush(stdout);
  }

  for(int i=0;i<cnt[8];i++){ setup(9,lev[8][i],17); blink(0,0,cb53); }
  printf("53-edge 9-families: %d classes (%ld raw)\n",c53,sols); fflush(stdout);
  sols=0;
  for(int i=0;i<c53;i++){ setup(10,l53[i],22); blink(0,0,cb75); }
  for(int i=0;i<cnt[9];i++){ setup(10,lev[9][i],21); blink(0,0,cb75); }
  printf("75-edge 10-families: %d classes (%ld raw)\n",c75,sols); fflush(stdout);
  FILE*fo=fopen("ext10.txt","w");
  for(int i=0;i<c75;i++){ u128 g=l75[i]; for(int a=0;a<10;a++)for(int b=a+1;b<10;b++)for(int c=b+1;c<10;c++) if(g>>T(a,b,c)&1) fprintf(fo,"%d%d%d ",a,b,c); fprintf(fo,"\n"); }
  fclose(fo);
  return 0; }
