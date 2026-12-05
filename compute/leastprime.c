/*
 * Least prime in the class k (mod p), k = 1, 2, for all primes p <= N.
 *
 * For each prime p (p > k) find the least prime s > k with s = k + j p and report a FAILURE if
 * p | j, i.e. s = k (mod p^2). By ShiftCriterion.criterion (Lean), a counterexample to
 * Pomerance's ordered conjecture (k = 1) or Subbarao-Yip 5.9 (k = 2) needs such a p >= 8192.
 * Composites are rejected only on proof (trial division or a failed base-2 strong test);
 * every reported least prime is confirmed by deterministic Miller-Rabin (12 bases, < 3.3e24).
 *
 * Build: gcc -O3 -march=native -fopenmp leastprime.c -o leastprime
 * Run:   ./leastprime N            (N <= 4e9 so that s < p^2 + 2 fits in 64 bits)
 * Output: per k the failure count, the largest j/p seen with its p, and the max j.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>

typedef unsigned __int128 u128;

static inline uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m) { return (uint64_t)((u128)a * b % m); }
static uint64_t powmod(uint64_t a, uint64_t e, uint64_t m) {
  uint64_t r = 1; a %= m;
  while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; }
  return r;
}
static int sprp(uint64_t n, uint64_t a) {
  uint64_t d = n - 1; int s = 0;
  while (!(d & 1)) { d >>= 1; s++; }
  uint64_t x = powmod(a, d, n);
  if (x == 1 || x == n - 1) return 1;
  for (int i = 1; i < s; i++) { x = mulmod(x, x, n); if (x == n - 1) return 1; }
  return 0;
}
static const uint32_t SMALL[] = {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97};
static int is_prime_full(uint64_t n) {
  static const uint64_t B[] = {2,3,5,7,11,13,17,19,23,29,31,37};
  if (n < 2) return 0;
  for (int i = 0; i < 12; i++) { if (n == B[i]) return 1; if (n % B[i] == 0) return 0; }
  for (int i = 0; i < 12; i++) if (!sprp(n, B[i])) return 0;
  return 1;
}
/* 1 = probably prime (base-2 SPRP after trial division), 0 = proven composite */
static int quick(uint64_t n) {
  if (n < 100) return is_prime_full(n);
  if (!(n & 1)) return 0;
  for (unsigned i = 0; i < sizeof SMALL / sizeof *SMALL; i++) if (n % SMALL[i] == 0) return 0;
  return sprp(n, 2);
}

typedef struct { uint64_t fails, maxj, maxj_p, checked; double ratio; uint64_t ratio_p; } stat_t;

static void least(uint64_t p, int k, stat_t *st) {
  uint64_t step = (p == 2) ? p : 2 * p;
  uint64_t j = (k == 1) ? ((p == 2) ? 1 : 2) : 1;   /* parity: s = k + j p must be odd */
  uint64_t jstep = (p == 2) ? 1 : 2;
  (void)step;
  for (;;) {
    uint64_t s = (uint64_t)k + j * p;
    if (s > (uint64_t)k && quick(s) && is_prime_full(s)) break;
    j += jstep;
  }
  st->checked++;
  if (j % p == 0) {
    st->fails++;
#pragma omp critical
    printf("FAILURE k=%d p=%llu least prime %llu is = k (mod p^2)\n", k, (unsigned long long)p,
           (unsigned long long)(k + j * p));
  }
  if (j > st->maxj) { st->maxj = j; st->maxj_p = p; }
  double r = (double)j / (double)p;
  if (r > st->ratio) { st->ratio = r; st->ratio_p = p; }
}

int main(int argc, char **argv) {
  uint64_t N = argc > 1 ? strtoull(argv[1], 0, 10) : 1000000ULL;
  if (N > 4000000000ULL) { fprintf(stderr, "N too large for 64-bit candidates\n"); return 1; }
  uint64_t R = (uint64_t)sqrt((double)N) + 2;
  char *base = calloc(R + 1, 1);
  for (uint64_t i = 2; i * i <= R; i++) if (!base[i]) for (uint64_t m = i * i; m <= R; m += i) base[m] = 1;
  uint64_t nb = 0; for (uint64_t i = 2; i <= R; i++) if (!base[i]) nb++;
  uint32_t *bp = malloc(nb * sizeof *bp); nb = 0;
  for (uint64_t i = 2; i <= R; i++) if (!base[i]) bp[nb++] = (uint32_t)i;

  const uint64_t SEG = 1 << 22;
  uint64_t nseg = N / SEG + 1;
  stat_t tot[3]; memset(tot, 0, sizeof tot);
#pragma omp parallel
  {
    stat_t loc[3]; memset(loc, 0, sizeof loc);
    char *seg = malloc(SEG);
#pragma omp for schedule(dynamic, 4)
    for (uint64_t g = 0; g < nseg; g++) {
      uint64_t lo = g * SEG, hi = lo + SEG; if (hi > N + 1) hi = N + 1;
      if (lo >= hi) continue;
      memset(seg, 0, hi - lo);
      for (uint64_t i = 0; i < nb; i++) {
        uint64_t q = bp[i]; if (q * q >= hi) break;
        uint64_t st = (lo + q - 1) / q * q; if (st < q * q) st = q * q;
        for (uint64_t m = st; m < hi; m += q) seg[m - lo] = 1;
      }
      for (uint64_t n = (lo < 2 ? 2 : lo); n < hi; n++) {
        if (seg[n - lo]) continue;
        least(n, 1, &loc[1]);
        if (n > 2) least(n, 2, &loc[2]);
      }
    }
#pragma omp critical
    for (int k = 1; k <= 2; k++) {
      tot[k].fails += loc[k].fails; tot[k].checked += loc[k].checked;
      if (loc[k].maxj > tot[k].maxj) { tot[k].maxj = loc[k].maxj; tot[k].maxj_p = loc[k].maxj_p; }
      if (loc[k].ratio > tot[k].ratio) { tot[k].ratio = loc[k].ratio; tot[k].ratio_p = loc[k].ratio_p; }
    }
    free(seg);
  }
  for (int k = 1; k <= 2; k++)
    printf("k=%d N=%llu primes=%llu failures=%llu maxj=%llu (p=%llu) max j/p=%.6f (p=%llu)\n", k,
           (unsigned long long)N, (unsigned long long)tot[k].checked, (unsigned long long)tot[k].fails,
           (unsigned long long)tot[k].maxj, (unsigned long long)tot[k].maxj_p, tot[k].ratio,
           (unsigned long long)tot[k].ratio_p);
  return 0;
}
