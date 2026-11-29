#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int n, out[32], memo[1<<16];

static int f(int S){
  if(S==0) return 0;
  if(memo[S]>=0) return memo[S];
  int best=0, T=S;
  while(T){ int v=__builtin_ctz(T); T&=T-1; int c=1+f(S & out[v]); if(c>best) best=c; }
  memo[S]=best; return best;
}
static int maxchain(void){ memset(memo,-1, sizeof(int)<<n); return f((1<<n)-1); }

/* orientation stored as bits: pair index (i,j) i<j */
static int npairs, orient_bits;
static unsigned int rngstate;
static unsigned int rnd(void){ rngstate = rngstate*1103515245u+12345u; return rngstate>>8; }

static void build(unsigned long long bits){
  for(int i=0;i<n;i++) out[i]=0;
  int k=0;
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){
    if((bits>>k)&1ULL) out[i]|=1<<j; else out[j]|=1<<i;
    k++;
  }
}

int main(int argc, char** argv){
  n = atoi(argv[1]); int target = atoi(argv[2]);
  int restarts = atoi(argv[3]); int steps = atoi(argv[4]);
  rngstate = argc>5 ? (unsigned)atoi(argv[5]) : 12345u;
  npairs = n*(n-1)/2;
  unsigned long long mask = (npairs==64)? ~0ULL : ((1ULL<<npairs)-1);
  unsigned long long bestbits=0; int bestval=99;
  for(int r=0;r<restarts;r++){
    unsigned long long bits=0;
    for(int k=0;k<npairs;k++) if(rnd()&1) bits |= 1ULL<<k;
    build(bits); int cur=maxchain();
    for(int s=0;s<steps;s++){
      int k=rnd()%npairs;
      bits ^= 1ULL<<k;
      build(bits); int val=maxchain();
      if(val<=cur){ cur=val; } else { bits ^= 1ULL<<k; build(bits); }
      if(cur<bestval){ bestval=cur; bestbits=bits; }
      if(cur<=target){ goto done; }
    }
  }
done:
  build(bestbits);
  printf("n=%d target<=%d achieved=%d rows=[", n, target, maxchain());
  for(int i=0;i<n;i++) printf("%d%s", out[i], i+1<n?", ":"]\n");
  for(int i=0;i<n;i++){
    printf("  %2d: ", i);
    for(int j=0;j<n;j++) printf("%d", (out[i]>>j)&1);
    printf("\n");
  }
  return 0;
}
