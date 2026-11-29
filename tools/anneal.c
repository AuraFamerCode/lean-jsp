#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static int n, out[32], memo[1<<16];
static int f(int S){ if(S==0) return 0; if(memo[S]>=0) return memo[S]; int best=0,T=S;
  while(T){int v=__builtin_ctz(T);T&=T-1;int c=1+f(S&out[v]);if(c>best)best=c;} memo[S]=best; return best;}
static int maxchain(void){ memset(memo,-1,sizeof(int)<<n); return f((1<<n)-1); }
static int npairs; static unsigned long long mask; static unsigned rs;
static unsigned rnd(void){ rs=rs*1103515245u+12345u; return rs>>8; }
static void build(unsigned long long b){ for(int i=0;i<n;i++)out[i]=0; int k=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ if((b>>k)&1) out[i]|=1<<j; else out[j]|=1<<i; k++; } }
int main(int argc,char**argv){
  n=atoi(argv[1]); int target=atoi(argv[2]); int restarts=atoi(argv[3]); int steps=atoi(argv[4]);
  rs=argc>5?(unsigned)atoi(argv[5]):999u; npairs=n*(n-1)/2; mask=npairs==64?~0ULL:((1ULL<<npairs)-1);
  int bestval=999; unsigned long long bestbits=0; double temp=1.5;
  for(int r=0;r<restarts;r++){
    unsigned long long bits=0; for(int k=0;k<npairs;k++) if(rnd()&1) bits|=1ULL<<k;
    build(bits); int cur=maxchain();
    for(int s=0;s<steps;s++){
      int flips=1+(rnd()%3);
      unsigned long long nb=bits; int ks[3];
      for(int q=0;q<flips;q++){int k=rnd()%npairs; ks[q]=k; nb^=1ULL<<k;}
      build(nb); int val=maxchain();
      if(val<=cur || ((double)(rnd()%1000)/1000.0) < exp(-(val-cur)/temp)){ bits=nb; cur=val; }
      else build(bits);
      if(cur<bestval){bestval=cur;bestbits=bits;}
      if(cur<=target) goto done;
      temp*=0.9995; if(temp<0.05) temp=0.05;
    }
  }
done:
  build(bestbits);
  printf("n=%d target<=%d achieved=%d rows=[",n,target,maxchain());
  for(int i=0;i<n;i++)printf("%d%s",out[i],i+1<n?", ":"]\n");
  return 0;
}
