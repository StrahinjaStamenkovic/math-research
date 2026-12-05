/*
 * Yip's forced sequence for shift k: the primes q such that q - k is a product of DISTINCT
 * earlier terms (q - k = 1 allowed only for the seed k+1). For k = 2 this is OEIS A110358
 * (q_1 = 3); for even k with k+1, 2k+1 prime it is Yip's q_{k,n} (seeds k+1, 2k+1).
 * Terms are generated in increasing order over all primes q <= N (segmented sieve).
 *
 * Build: gcc -O3 -march=native forced.c -o forced -lm
 * Run:   ./forced k N   -> prints the number of terms, the last terms, and writes forced_k<k>.txt
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

static uint64_t *T; static size_t nT = 0, capT = 0;
static void push(uint64_t q) { if (nT == capT) { capT = capT ? 2 * capT : 1024; T = realloc(T, capT * sizeof *T); } T[nT++] = q; }
static int is_term(uint64_t x) {  /* binary search */
  size_t lo = 0, hi = nT;
  while (lo < hi) { size_t m = (lo + hi) / 2; if (T[m] < x) lo = m + 1; else hi = m; }
  return lo < nT && T[lo] == x;
}
/* q - k is a squarefree product of terms? */
static int forced(uint64_t n) {
  if (n == 1) return 1;
  for (size_t i = 0; i < nT; i++) {
    uint64_t t = T[i];
    if (t * t > n) break;
    if (n % t == 0) { n /= t; if (n % t == 0) return 0; if (n == 1) return 1; }
  }
  /* remaining cofactor must be a single term not yet used (squarefreeness: it exceeds the
     divisors removed so far, since only terms with t*t <= n were removed) */
  return is_term(n);
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: forced k N\n"); return 1; }
  uint64_t k = strtoull(argv[1], 0, 10), N = strtoull(argv[2], 0, 10);
  uint64_t R = (uint64_t)sqrt((double)N) + 2;
  char *base = calloc(R + 1, 1);
  for (uint64_t i = 2; i * i <= R; i++) if (!base[i]) for (uint64_t m = i * i; m <= R; m += i) base[m] = 1;
  uint32_t *bp = malloc((R + 1) * sizeof *bp); size_t nb = 0;
  for (uint64_t i = 2; i <= R; i++) if (!base[i]) bp[nb++] = (uint32_t)i;
  const uint64_t SEG = 1 << 24; char *seg = malloc(SEG);
  for (uint64_t lo = 0; lo <= N; lo += SEG) {
    uint64_t hi = lo + SEG; if (hi > N + 1) hi = N + 1;
    memset(seg, 0, hi - lo);
    for (size_t i = 0; i < nb; i++) {
      uint64_t q = bp[i]; if (q * q >= hi) break;
      uint64_t st = (lo + q - 1) / q * q; if (st < q * q) st = q * q;
      for (uint64_t m = st; m < hi; m += q) seg[m - lo] = 1;
    }
    for (uint64_t q = (lo < 2 ? 2 : lo); q < hi; q++) {
      if (seg[q - lo] || q <= k) continue;
      if (forced(q - k)) push(q);
    }
  }
  char name[64]; snprintf(name, sizeof name, "forced_k%llu.txt", (unsigned long long)k);
  FILE *f = fopen(name, "w");
  for (size_t i = 0; i < nT; i++) fprintf(f, "%llu\n", (unsigned long long)T[i]);
  fclose(f);
  printf("k=%llu N=%llu terms=%zu", (unsigned long long)k, (unsigned long long)N, nT);
  if (nT) printf(" last=%llu", (unsigned long long)T[nT - 1]);
  double lg = 0; for (size_t i = 0; i < nT; i++) lg += log10((double)T[i]);
  printf(" log10(prod^2)=%.1f\n", 2 * lg);
  return 0;
}
