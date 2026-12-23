// C308: the DropRatioMin word of Order n (minword_01.cpp without allocation in the search: the GMP values per
// depth in preallocated mpz_class, mpz_ operations in place on them). Depth-first over the admissible words of
// Order n (length L = p2(n), n ones, 3^(ones of each proper prefix) > 2^(its length)), ones first; at a prefix
// of length l with j ones: partial rho, residue r = c mod 2^l, y = T^l(r). The ratio of a word is
// 3^n/2^L + rho/(2^L c), so a word beats the best (rho_b, c_b) iff rho c_b < rho_b c; a prefix is cut when
// rho_lo c_b >= rho_b c_hi, rho_lo = 3^(n-j) rho + 2^l S(j) (the ones left at once), c_hi = r + 2^L - 2^l.
// Per Order one line: n, L, the word, c, the ratio, the nodes.
// Usage: minword_02 n0 n1
// Build: clang++ -O2 -std=c++20 -o _tmp/minword_02 minword_02.cpp
//            -I/opt/homebrew/include -L/opt/homebrew/lib -lgmpxx -lgmp
#include <gmpxx.h>
#include <charconv>
#include <cstdio>
#include <cstring>
#include <string>
#include <vector>

static int                     n, L;
static long long               nodes;
static mpz_class               M_, rb_, cb_, lo_, hi_, u_, v_;   // best rho_b, c_b; scratch
static std::vector<mpz_class>  rho_, res_, y_, p3_, S_, p2_;     // rho, r, y per depth; 3^k; S(j); 2^k
#define Z(x) (x).get_mpz_t()
#define M  Z(M_)
#define rb Z(rb_)
#define cb Z(cb_)
#define lo Z(lo_)
#define hi Z(hi_)
#define u  Z(u_)
#define v  Z(v_)
#define rho(k) Z(rho_[k])
#define res(k) Z(res_[k])
#define y(k)   Z(y_[k])
#define p3(k)  Z(p3_[k])
#define S(k)   Z(S_[k])
#define p2(k)  Z(p2_[k])
static std::string             w, wb;
static bool                    have;

static void go(int l, int j) {
  nodes++;
  if (L == l) {
    if (n != j) return;
    if (have) { mpz_mul(u, rho(l), cb); mpz_mul(v, rb, res(l)); }
    if (!have || mpz_cmp(u, v) < 0) { mpz_set(rb, rho(l)); mpz_set(cb, res(l)); wb = w; have = true; }
    return;
  }
  if (have) {
    mpz_mul(lo, p3(n - j), rho(l));
    mpz_mul_2exp(u, S(j), l); mpz_add(lo, lo, u);                    // rho_lo
    mpz_add(hi, res(l), M); mpz_sub(hi, hi, p2(l));                  // c_hi
    mpz_mul(u, lo, cb); mpz_mul(v, rb, hi);
    if (mpz_cmp(u, v) >= 0) return;
  }
  for (int a = 1; a >= 0; a--) {
    int j2 = j + a;
    if (j2 > n) continue;
    if (l + 1 < L && mpz_cmp(p3(j2), p2(l + 1)) <= 0) continue;
    mpz_set(res(l + 1), res(l)); mpz_set(y(l + 1), y(l));
    if (a != mpz_odd_p(y(l))) {
      mpz_setbit(res(l + 1), l);                                        // r + 2^l (r < 2^l)
      mpz_add(y(l + 1), y(l + 1), p3(j));
    }
    if (a) { mpz_mul_ui(y(l + 1), y(l + 1), 3); mpz_add_ui(y(l + 1), y(l + 1), 1); }
    mpz_fdiv_q_2exp(y(l + 1), y(l + 1), 1);
    if (a) { mpz_mul_ui(rho(l + 1), rho(l), 3); mpz_add(rho(l + 1), rho(l + 1), p2(l)); }
    else mpz_set(rho(l + 1), rho(l));
    w.push_back(a ? '1' : '0');
    go(l + 1, j2);
    w.pop_back();
  }
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: minword_02 n0 n1\n"); return 1; }
  int n0 = 0;
  int n1 = 0;
  std::from_chars(argv[1], argv[1] + strlen(argv[1]), n0);
  std::from_chars(argv[2], argv[2] + strlen(argv[2]), n1);
  for (n = n0; n <= n1; n++) {
    mpz_class t3; mpz_ui_pow_ui(Z(t3), 3, n);
    L = int(mpz_sizeinbase(Z(t3), 2));
    for (auto *vec : {&rho_, &res_, &y_}) {
      vec->assign(L + 1, 0);
      for (auto &x : *vec) mpz_realloc2(Z(x), 4 * L);
    }
    p3_.assign(n + 2, 1); p2_.assign(L + 2, 1); S_.assign(n + 1, 0);
    for (int k = 1; k < n + 2; k++) p3_[k] = 3 * p3_[k - 1];
    for (int k = 1; k < L + 2; k++) p2_[k] = 2 * p2_[k - 1];
    for (int jj = n - 1; jj >= 0; jj--) S_[jj] = p3_[n - 1 - jj] + 2 * S_[jj + 1];
    M_ = p2_[L];
    nodes = 0; have = false; w.clear();
    go(0, 0);
    mpz_class num = t3 * cb_ + rb_, den = M_ * cb_, g;
    mpz_gcd(Z(g), Z(num), Z(den)); num /= g; den /= g;
    printf("%d %d min %s c %s ratio %s/%s nodes %lld\n", n, L, wb.c_str(), cb_.get_str().c_str(),
           num.get_str().c_str(), den.get_str().c_str(), nodes);
    fflush(stdout);
  }
  return 0;
}
