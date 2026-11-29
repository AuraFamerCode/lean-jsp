/* learn.c -- an improving search for tournaments with a bounded chain.
 *
 * The plain hill climber in `search_tournament.c` gets stuck immediately: with
 * a maximum chain of `k`, most single-edge flips leave it at `k`, so there is no
 * direction to descend. Two changes fix that, and both make the search *learn*:
 *
 * 1. **A secondary objective.** Every table is scored by a pair
 *    `(max chain length, number of maximum chains)`, compared lexicographically.
 *    Among all tables with the same longest chain, the search walks towards the
 *    ones with fewer longest chains, which is a real gradient. `score.cnt` is
 *    computed by the same subset recursion as the length: with
 *    `f(S) = max_{v in S} (1 + f(S & out v))`, the number of longest chains is
 *    `cnt(S) = sum of cnt(S & out v) over the v attaining f(S)`, and `cnt(0) = 1`.
 *
 * 2. **A temperature that learns.** The annealing temperature follows the
 *    measured failure rate: it is multiplied up when a window of moves produced no
 *    improvement, and down when one arrived. That replaces the fixed geometric
 *    cooling schedule of `anneal.c`, which is either too hot or too cold in one
 *    place and cannot be tuned separately for each `n`.
 *
 * And it learns *between* runs: the best table found for each `(n, bound)` is
 * written to `tools/learned.txt` and read back at the start of the next run, so a
 * later search continues from the best table an earlier one left. The file records
 * `n`, the chain bound asked for, the best maximum chain seen, the number of
 * longest chains of that table, and the table itself.
 *
 * This is a heuristic. Nothing here is a proof; a table it prints is only a
 * candidate that `tools/check_table.py` and the Lean file then check.
 *
 *   cc -O2 -o learn learn.c -lm && ./learn 12 4 200000 3 1
 *   ./learn <n> <chain bound> <steps> <restarts> <seed> [<goal count>]
 *
 * The run stops early only when the table reaches the chain bound *and* has at
 * most `<goal count>` longest chains (default 1), so a second run on the same
 * `(n, bound)` keeps improving the table the first one saved.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define MAXN 32
#define MAXSET (1 << 16)

static int n, out[MAXN];
static int flen[MAXSET];       /* max chain length of a subset */
static long long fcnt[MAXSET];  /* number of chains attaining it */
static int npairs;
static unsigned rs;
static unsigned rnd(void) { rs = rs * 1103515245u + 12345u; return rs >> 8; }

static void build(unsigned long long b) {
  for (int i = 0; i < n; i++) out[i] = 0;
  int k = 0;
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++) {
      if ((b >> k) & 1ULL) out[i] |= 1 << j;
      else out[j] |= 1 << i;
      k++;
    }
}

static void solve(int S) {
  if (flen[S] >= 0) return;
  int best = 0;
  long long cnt = 0;
  for (int T = S; T; T &= T - 1) {
    int v = __builtin_ctz(T);
    solve(S & out[v]);
    int c = 1 + flen[S & out[v]];
    if (c > best) { best = c; cnt = fcnt[S & out[v]]; }
    else if (c == best) cnt += fcnt[S & out[v]];
  }
  if (S == 0) cnt = 1;
  flen[S] = best;
  fcnt[S] = cnt;
}

/* the score of the current orientation: length * 10^6 + number of longest chains
   (capped), smaller is better */
static long long score(int *len, long long *count) {
  memset(flen, -1, sizeof(int) << n);
  solve((1 << n) - 1);
  *len = flen[(1 << n) - 1];
  *count = fcnt[(1 << n) - 1];
  long long c = *count > 999999 ? 999999 : *count;
  return (long long)*len * 1000000 + c;
}

static int load(const char *path, int nq, int bound, unsigned long long *bits,
                int *len, long long *count) {
  FILE *f = fopen(path, "r");
  if (!f) return 0;
  char line[512];
  int found = 0;
  while (fgets(line, sizeof line, f)) {
    int fn, fb, fl; long long fc;
    if (sscanf(line, "n=%d bound=%d best=%d count=%lld", &fn, &fb, &fl, &fc) != 4)
      continue;
    if (fn != nq || fb != bound) continue;
    char *p = strstr(line, "rows=");
    if (!p) continue;
    p += 5;
    unsigned long long b = 0;
    int k = 0, v, used = 0;
    while (k < npairs && sscanf(p, "%d%n", &v, &used) == 1) {
      if (v) b |= 1ULL << k;
      k++;
      p += used;                    /* %n: sscanf does not move the pointer */
      while (*p == ' ') p++;
    }
    if (k != npairs) continue;
    *bits = b;
    *len = fl;
    *count = fc;
    found = 1;
    break;
  }
  fclose(f);
  return found;
}

static void save(const char *path, int bound, int len, long long count,
                 unsigned long long bits) {
  /* keep one line per (n, bound): rewrite the file without the old one */
  char tmp[256];
  snprintf(tmp, sizeof tmp, "%s.tmp", path);
  FILE *o = fopen(tmp, "w");
  FILE *f = fopen(path, "r");
  char line[512];
  if (f) {
    while (fgets(line, sizeof line, f)) {
      int fn, fb, fl;
      long long fc;
      if (sscanf(line, "n=%d bound=%d best=%d count=%lld", &fn, &fb, &fl, &fc) == 4)
        if (fn == n && fb == bound) continue;
      fputs(line, o);
    }
    fclose(f);
  }
  fprintf(o, "n=%d bound=%d best=%d count=%lld rows=", n, bound, len, count);
  for (int k = 0; k < npairs; k++) fprintf(o, "%d%s", (int)((bits >> k) & 1ULL),
                                            k + 1 < npairs ? " " : "");
  fprintf(o, "\n");
  fclose(o);
  rename(tmp, path);
}

int main(int argc, char **argv) {
  n = atoi(argv[1]);
  int bound = atoi(argv[2]);
  int steps = atoi(argv[3]);
  int restarts = atoi(argv[4]);
  rs = argc > 5 ? (unsigned)atoi(argv[5]) : 1u;
  int goalcnt = argc > 6 ? atoi(argv[6]) : 1;
  if (n > 16) { printf("this build handles n <= 16\n"); return 1; }
  npairs = n * (n - 1) / 2;
  const char *path = "tools/learned.txt";

  unsigned long long bestbits = 0;
  int bestlen = 999;
  long long bestcnt = 0;
  int have = load(path, n, bound, &bestbits, &bestlen, &bestcnt);
  if (have) {
    build(bestbits);
    int l; long long c;
    score(&l, &c);
    printf("starting from the learned table: n=%d bound=%d best=%d count=%lld\n",
           n, bound, l, c);
    bestlen = l;
    bestcnt = c;
  } else {
    for (int k = 0; k < npairs; k++)
      if (rnd() & 1) bestbits |= 1ULL << k;
    int l; long long c;
    build(bestbits);
    score(&l, &c);
    bestlen = l;
    bestcnt = c;
  }

  double temp = 1.0;
  long long iters = 0;
  for (int r = 0; r < restarts; r++) {
    unsigned long long bits = bestbits;
    /* a restart kicks a few edges, so a local optimum is left behind */
    if (r > 0) {
      int kicks = 2 + (int)(rnd() % (npairs / 2));
      for (int q = 0; q < kicks; q++) bits ^= 1ULL << (rnd() % npairs);
    }
    build(bits);
    int curlen; long long curcnt;
    long long cur = score(&curlen, &curcnt);
    int sinceImprove = 0;
    long accepts = 0, tries = 0;
    for (int s = 0; s < steps; s++) {
      int flips = 1 + (int)(rnd() % 3);
      unsigned long long nb = bits;
      for (int q = 0; q < flips; q++) nb ^= 1ULL << (rnd() % npairs);
      build(nb);
      int vl; long long vc;
      long long val = score(&vl, &vc);
      tries++;
      int down = val <= cur;
      double p = down ? 1.0 : exp(-(double)(val - cur) / (temp * 1000000.0));
      if (down || (double)(rnd() % 100000) / 100000.0 < p) {
        bits = nb; cur = val; curlen = vl; curcnt = vc;
        accepts++;
        if (cur < (long long)bestlen * 1000000 + (bestcnt > 999999 ? 999999 : bestcnt)) {
          bestbits = bits;
          bestlen = curlen;
          bestcnt = curcnt;
          save(path, bound, bestlen, bestcnt, bestbits);
          sinceImprove = 0;
          temp *= 0.9;
          if (temp < 0.02) temp = 0.02;
        }
      } else {
        build(bits);
      }
      sinceImprove++;
      /* the learning part: the temperature follows the measured acceptance rate */
      if (sinceImprove % 500 == 0) {
        double rate = (double)accepts / (double)tries;
        if (rate < 0.01) { temp *= 1.7; if (temp > 6.0) temp = 6.0; }
        else if (rate > 0.30) { temp *= 0.7; if (temp < 0.02) temp = 0.02; }
        accepts = 0; tries = 0;
      }
      iters++;
      if (curlen <= bound && curcnt <= goalcnt) goto done;
    }
  }
done:
  build(bestbits);
  int len; long long count;
  score(&len, &count);
  printf("n=%d bound<=%d best chain=%d longest-chain count=%lld after %lld moves, temp=%.2f\n",
         n, bound, len, count, iters, temp);
  printf("rows=[");
  for (int i = 0; i < n; i++) printf("%d%s", out[i], i + 1 < n ? ", " : "]\n");
  return 0;
}
