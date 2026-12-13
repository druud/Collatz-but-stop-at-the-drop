-- SPDX-License-Identifier: MIT
import AcceleratedCollatz.TParity

/-!
  The rule of the fractions (C326, C328). A start a/b of T with b odd runs, in numerators,
  under y ↦ (3 y + b)/2 (y odd), y/2 (y even): the grid (1/b)ℤ. The integers are b = 1.

  * `iterate_shift`: T_b^L(y + i 2^L) = T_b^L(y) + i 3^n, n the number of odd steps among the
    first L steps from y (`odds`); i any integer.
  * `iterate_scale`, `odds_scale`: T_b^L(b x) = b T_1^L(x), with the same odd steps.
  * `grid_value`: the start b c - p 2^L reaches b v - p 3^n after L steps, v = T_1^L(c) and n the
    odd steps of c.
  * `fails_iff`: its value after L steps is not below it exactly when b (c - v) ≤ p (2^L - 3^n):
    with e = c - v and d = 2^L - 3^n, when b e ≤ p d.
  * `grid_value_nat`, `fails_iff_nat`: the same for a natural number c, with `tStep`, `tBits`
    and `order`.
-/

namespace AcceleratedCollatz.Grid

/-- The map on the numerators of the grid (1/b)ℤ. -/
def T (b : ℤ) (y : ℤ) : ℤ := if y % 2 = 1 then (3 * y + b) / 2 else y / 2

/-- The number of odd steps among the first L steps from y. -/
def odds (b : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | L + 1, y => (if y % 2 = 1 then 1 else 0) + odds b L (T b y)

/-- One step on y + 2 k: 3 k more after an odd step, k more after an even step. -/
theorem T_add_two_mul (b y k : ℤ) (hb : b % 2 = 1) :
    T b (y + 2 * k) = T b y + (if y % 2 = 1 then 3 else 1) * k := by
  unfold T
  split_ifs <;> omega

theorem iterate_shift (b : ℤ) (hb : b % 2 = 1) (L : ℕ) (y i : ℤ) :
    (T b)^[L] (y + i * 2 ^ L) = (T b)^[L] y + i * 3 ^ odds b L y := by
  induction L generalizing y i with
  | zero =>
    simp [odds]
  | succ L ih =>
    have hy : y + i * 2 ^ (L + 1) = y + 2 * (i * 2 ^ L) := by
      ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hy, T_add_two_mul b y _ hb]
    by_cases h : y % 2 = 1
    · simp only [h, ↓reduceIte]
      rw [← mul_assoc, ih, odds]
      simp only [h, ↓reduceIte]
      ring
    · simp only [h, ↓reduceIte]
      rw [one_mul, ih, odds]
      simp only [h, ↓reduceIte]
      ring

/-- For odd b, b x has the parity of x. -/
theorem mul_emod_two (b x : ℤ) (hb : b % 2 = 1) : (b * x) % 2 = x % 2 := by
  rw [Int.mul_emod, hb, one_mul, Int.emod_emod_of_dvd _ (dvd_refl 2)]

theorem T_scale (b x : ℤ) (hb : b % 2 = 1) : T b (b * x) = b * T 1 x := by
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, x = 2 * m := ⟨x / 2, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k, k = b * m := ⟨_, rfl⟩
    have e1 : T b (2 * k) = k := by
      unfold T
      split_ifs <;> omega
    have e2 : T 1 (2 * m) = m := by
      unfold T
      split_ifs <;> omega
    have e3 : b * (2 * m) = 2 * k := by
      rw [hk]
      ring
    rw [e3, e1, e2, hk]
  · obtain ⟨m, rfl⟩ : ∃ m, x = 2 * m + 1 := ⟨x / 2, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k, k = b * m := ⟨_, rfl⟩
    have e1 : T b (2 * k + b) = 3 * k + 2 * b := by
      unfold T
      split_ifs <;> omega
    have e2 : T 1 (2 * m + 1) = 3 * m + 2 := by
      unfold T
      split_ifs
      omega
    have e3 : b * (2 * m + 1) = 2 * k + b := by
      rw [hk]
      ring
    rw [e3, e1, e2, hk]
    ring

theorem iterate_scale (b : ℤ) (hb : b % 2 = 1) (L : ℕ) (x : ℤ) :
    (T b)^[L] (b * x) = b * (T 1)^[L] x := by
  induction L generalizing x with
  | zero =>
    rfl
  | succ L ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, T_scale b x hb, ih]

theorem odds_scale (b : ℤ) (hb : b % 2 = 1) (L : ℕ) (x : ℤ) :
    odds b L (b * x) = odds 1 L x := by
  induction L generalizing x with
  | zero =>
    rfl
  | succ L ih =>
    rw [odds, odds, T_scale b x hb, ih, mul_emod_two b x hb]

/-- The start b c - p 2^L after L steps: b v - p 3^n. -/
theorem grid_value (b c p : ℤ) (L : ℕ) (hb : b % 2 = 1) :
    (T b)^[L] (b * c - p * 2 ^ L) = b * (T 1)^[L] c - p * 3 ^ odds 1 L c := by
  have h : b * c - p * 2 ^ L = b * c + -p * 2 ^ L := by
    ring
  rw [h, iterate_shift b hb, iterate_scale b hb, odds_scale b hb]
  ring

/-- The rule of the fractions: the start b c - p 2^L fails exactly when b e ≤ p d. -/
theorem fails_iff (b c p : ℤ) (L : ℕ) (hb : b % 2 = 1) :
    b * c - p * 2 ^ L ≤ (T b)^[L] (b * c - p * 2 ^ L) ↔
      b * (c - (T 1)^[L] c) ≤ p * (2 ^ L - 3 ^ odds 1 L c) := by
  rw [grid_value b c p L hb]
  have key : b * (T 1)^[L] c - p * 3 ^ odds 1 L c - (b * c - p * 2 ^ L) =
      p * (2 ^ L - 3 ^ odds 1 L c) - b * (c - (T 1)^[L] c) := by
    ring
  constructor
  · intro h
    have h0 := sub_nonneg.mpr h
    rw [key] at h0
    exact sub_nonneg.mp h0
  · intro h
    have h0 := sub_nonneg.mpr h
    rw [← key] at h0
    exact sub_nonneg.mp h0

theorem T_one_natCast (x : ℕ) : T 1 (x : ℤ) = (tStep x : ℤ) := by
  unfold T tStep
  split_ifs <;> omega

theorem iterate_one_natCast (L x : ℕ) : (T 1)^[L] (x : ℤ) = (tStep^[L] x : ℤ) := by
  induction L generalizing x with
  | zero =>
    rfl
  | succ L ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, T_one_natCast, ih]

theorem odds_one_natCast (L x : ℕ) : odds 1 L (x : ℤ) = order (tBits x L) := by
  induction L generalizing x with
  | zero =>
    simp [odds, tBits, order]
  | succ L ih =>
    rw [odds, tBits, order_cons, T_one_natCast, ih]
    by_cases h : x % 2 = 1
    · have h' : (x : ℤ) % 2 = 1 := by
        omega
      simp [h, h']
      ring
    · have h' : ¬ (x : ℤ) % 2 = 1 := by
        omega
      simp [h, h']

/-- `grid_value` for a natural number c. -/
theorem grid_value_nat (b p : ℤ) (c L : ℕ) (hb : b % 2 = 1) :
    (T b)^[L] (b * c - p * 2 ^ L) = b * (tStep^[L] c : ℕ) - p * 3 ^ order (tBits c L) := by
  rw [grid_value b c p L hb, iterate_one_natCast, odds_one_natCast]

/-- `fails_iff` for a natural number c. -/
theorem fails_iff_nat (b p : ℤ) (c L : ℕ) (hb : b % 2 = 1) :
    b * c - p * 2 ^ L ≤ (T b)^[L] (b * c - p * 2 ^ L) ↔
      b * (c - (tStep^[L] c : ℕ)) ≤ p * (2 ^ L - 3 ^ order (tBits c L)) := by
  rw [fails_iff b c p L hb, iterate_one_natCast, odds_one_natCast]

end AcceleratedCollatz.Grid
