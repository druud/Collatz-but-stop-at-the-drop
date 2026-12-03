-- SPDX-License-Identifier: MIT
import Mathlib.Tactic

/-!
  The near-root lemma (C275, C278), for any odd multiplier q ≥ 3. A staircase of Order n + 1 in
  the 2,q lattice has the points q^(n-m) 2^(k m), m ≤ n, with 2^(k m) ≤ q^m (k 1 ≥ 1, so
  the second point is below q^n). Its sum rho is below (n + 1) q^n ≤ (q + 1)^(n + 1) - q^(n + 1).

  * `rho_lt`: rho < (n + 1) q^n for n ≥ 1.
  * `binom_le`: q^(n+1) + (n + 1) q^n ≤ (q + 1)^(n + 1).
  * `near_root`: a cycle point x* = rho/d ≥ 1 (d = 2^L - q^(n+1) ≤ rho) needs 2^L < (q + 1)^(n+1).
  * `mersenne_shield`: for q + 1 = 2^a and L = a (n + 1), every staircase has rho < d:
    no cycle point x* ≥ 1 (the shield: q = 7, Orders 2..5).
-/

namespace AcceleratedCollatz.NearRoot

/-- The sum of the staircase points. -/
def rho (q n : ℕ) (k : ℕ → ℕ) : ℕ := ∑ m ∈ Finset.range (n + 1), q ^ (n - m) * 2 ^ k m

theorem rho_lt (q n : ℕ) (k : ℕ → ℕ) (hq : Odd q) (hq3 : 3 ≤ q) (hn : 1 ≤ n)
    (hk : ∀ m ≤ n, 2 ^ k m ≤ q ^ m) (hk1 : 1 ≤ k 1) :
    rho q n k < (n + 1) * q ^ n := by
  have hle : ∀ m ∈ Finset.range (n + 1), q ^ (n - m) * 2 ^ k m ≤ q ^ n := by
    intro m hm
    have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    calc q ^ (n - m) * 2 ^ k m ≤ q ^ (n - m) * q ^ m := Nat.mul_le_mul_left _ (hk m hm')
      _ = q ^ n := by rw [← pow_add, Nat.sub_add_cancel hm']
  have h1 : q ^ (n - 1) * 2 ^ k 1 < q ^ n := by
    have hlt : 2 ^ k 1 < q := by
      rcases (hk 1 hn).lt_or_eq with h | h
      · simpa using h
      · exfalso
        have he : Even (2 ^ k 1) := (Nat.even_pow' (by omega)).mpr even_two
        rw [h, pow_one] at he
        exact (Nat.not_even_iff_odd.mpr hq) he
    calc q ^ (n - 1) * 2 ^ k 1 < q ^ (n - 1) * q :=
          Nat.mul_lt_mul_of_pos_left hlt (pow_pos (by omega) _)
      _ = q ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
  calc rho q n k < ∑ _m ∈ Finset.range (n + 1), q ^ n :=
        Finset.sum_lt_sum hle ⟨1, Finset.mem_range.mpr (by omega), h1⟩
    _ = (n + 1) * q ^ n := by simp

theorem binom_le (q n : ℕ) : q ^ (n + 1) + (n + 1) * q ^ n ≤ (q + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc q ^ (n + 2) + (n + 2) * q ^ (n + 1)
        ≤ (q + 1) * (q ^ (n + 1) + (n + 1) * q ^ n) := by
          have : q ^ (n + 2) + (n + 2) * q ^ (n + 1)
              = q ^ (n + 2) + (n + 1) * q ^ (n + 1) + q ^ (n + 1) := by ring
          have h2 : (q + 1) * (q ^ (n + 1) + (n + 1) * q ^ n)
              = q ^ (n + 2) + (n + 1) * q ^ (n + 1) + q ^ (n + 1) + (n + 1) * q ^ n := by ring
          omega
      _ ≤ (q + 1) * (q + 1) ^ (n + 1) := Nat.mul_le_mul_left _ ih
      _ = (q + 1) ^ (n + 2) := by ring

/-- The near-root lemma: d = 2^L - q^(n+1) ≤ rho forces 2^L < (q + 1)^(n+1). -/
theorem near_root (q n L : ℕ) (k : ℕ → ℕ) (hq : Odd q) (hq3 : 3 ≤ q) (hn : 1 ≤ n)
    (hk : ∀ m ≤ n, 2 ^ k m ≤ q ^ m) (hk1 : 1 ≤ k 1)
    (hd : 2 ^ L - q ^ (n + 1) ≤ rho q n k) : 2 ^ L < (q + 1) ^ (n + 1) := by
  have h1 := rho_lt q n k hq hq3 hn hk hk1
  have h2 := binom_le q n
  omega

/-- The Mersenne shield: q + 1 = 2^a, L = a (n + 1): rho < d for every staircase. -/
theorem mersenne_shield (q n a : ℕ) (k : ℕ → ℕ) (hq : Odd q) (hq3 : 3 ≤ q) (hn : 1 ≤ n)
    (ha : q + 1 = 2 ^ a) (hk : ∀ m ≤ n, 2 ^ k m ≤ q ^ m) (hk1 : 1 ≤ k 1) :
    rho q n k < 2 ^ (a * (n + 1)) - q ^ (n + 1) := by
  by_contra h
  have := near_root q n (a * (n + 1)) k hq hq3 hn hk hk1 (Nat.le_of_not_lt h)
  rw [pow_mul, ← ha] at this
  exact lt_irrefl _ this

end AcceleratedCollatz.NearRoot
