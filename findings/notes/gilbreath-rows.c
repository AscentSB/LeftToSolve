#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  long R=atol(argv[1]); long N=R+5; long lim=N*30+100;
  char*s=calloc(lim,1); int*d=malloc(sizeof(int)*N); long c=0;
  for(long i=2;i<lim&&c<N;i++){ if(!s[i]){ d[c++]=i; for(long j=i*i;j<lim;j+=i) s[j]=1; } }
  if(c<N){printf("not enough primes\n");return 1;}
  long len=N; long bad2=0,bad3=0,lead=0; int maxe=0;
  for(long r=0;r<=R;r++){
    if(r>=500){
      if(d[0]!=1) {lead++; if(lead<5) printf("lead!=1 r=%ld\n",r);}
      if(d[1]==0 && d[2]>2){bad2++; if(bad2<10) printf("H2 fail r=%ld d1=%d d2=%d\n",r,d[1],d[2]);}
      if(d[1]==2 && d[2]>4){bad3++; if(bad3<10) printf("H3 fail r=%ld d1=%d d2=%d\n",r,d[1],d[2]);}
      if(d[2]>maxe) maxe=d[2];
    }
    len--; for(long n=0;n<len;n++){int x=d[n+1]-d[n]; d[n]=x<0?-x:x;}
  }
  printf("R=%ld bad2=%ld bad3=%ld lead=%ld max d2=%d\n",R,bad2,bad3,lead,maxe);
}
