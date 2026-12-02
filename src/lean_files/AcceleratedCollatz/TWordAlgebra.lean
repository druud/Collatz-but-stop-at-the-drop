-- SPDX-License-Identifier: MIT
import AcceleratedCollatz.TCongruenceSplit

/-!
  The word algebra (C257, C259, C260). An element a e₊ + b e₋ + r ε of the algebra spanned by
  two orthogonal idempotents e₊, e₋ (e₊ + e₋ = 1, e₊ e₋ = 0: the split-complex numbers, whose
  zero divisors they are) and the dual unit ε = e₊ ε e₋ (ε² = 0); as a matrix [[a, r], [0, b]],
  an upper-triangular element of M₂ = Cl(1,1). The product is
  (a, b, r) (a', b', r') = (a a', b b', a r' + r b').

  * `wordElem_eq`: with the letters 0 = e₊ + 2e₋ and 1 = 3e₊ + 2e₋ + ε, later letters on the
    left, a word s is 3^(order s) e₊ + 2^|s| e₋ + rho s ε: the split-complex part carries the
    floor 3^n/2^L (the ratio of its two zero-divisor parts), the dual part the constant rho.
  * `cycle_conj`: with 2^L ≠ 3^n and the cycle point x* = rho/(2^L - 3^n), the word is its
    split-complex part conjugated by the translation 1 + x* ε.
  * `intertwine`: a start x of s has W (1 + x ε) = (1 + T^L(x) ε) D, D the split-complex part.
  * `start_conj`, `drop_iff_conj`: conjugated by 1 + x ε the word is D - (d x - rho) ε, and x
    drops at the end of s exactly when that ε coefficient is negative (d = 2^L - 3^n).
-/

namespace AcceleratedCollatz.WordAlgebra

open AcceleratedCollatz

/-- a e₊ + b e₋ + r ε. -/
@[ext] structure Elem (R : Type*) where
  a : R
  b : R
  r : R

variable {R : Type*} [CommRing R]

/-- The product: e₊ ε = ε = ε e₋, ε e₊ = e₋ ε = ε² = 0. -/
def mul (x y : Elem R) : Elem R := ⟨x.a * y.a, x.b * y.b, x.a * y.r + x.r * y.b⟩

/-- The unit e₊ + e₋. -/
def one : Elem R := ⟨1, 1, 0⟩

theorem mul_assoc (x y z : Elem R) : mul (mul x y) z = mul x (mul y z) := by
  ext <;> simp only [mul] <;> ring

theorem one_mul (x : Elem R) : mul one x = x := by
  ext <;> simp [mul, one]

theorem mul_one (x : Elem R) : mul x one = x := by
  ext <;> simp [mul, one]

/-- The letters: 0 = e₊ + 2e₋, 1 = 3e₊ + 2e₋ + ε. -/
def letter (b : Bool) : Elem ℕ := if b then ⟨3, 2, 1⟩ else ⟨1, 2, 0⟩

/-- A word, later letters on the left: W (b :: t) = W t · letter b. -/
def wordElem : List Bool → Elem ℕ
  | [] => ⟨1, 1, 0⟩
  | b :: t => ⟨(wordElem t).a * (letter b).a, (wordElem t).b * (letter b).b,
      (wordElem t).a * (letter b).r + (wordElem t).r * (letter b).b⟩

/-- The word element is 3^(order s) e₊ + 2^|s| e₋ + rho s ε. -/
theorem wordElem_eq (s : List Bool) :
    wordElem s = ⟨3 ^ order s, 2 ^ s.length, rho s⟩ := by
  induction s with
  | nil => rfl
  | cons b t ih =>
    have hr : rho (b :: t) = 3 ^ order t * rho [b] + 2 * rho t := by
      have h := rho_append [b] t
      simpa using h
    have hrb : rho [b] = if b then 1 else 0 := by
      cases b <;> rfl
    rw [wordElem, ih]
    ext
    · cases b <;> simp [letter, order_cons, pow_succ]
    · cases b <;> simp [letter, pow_succ]
    · rw [hr, hrb]
      cases b <;> simp [letter] <;> ring

/-- The word over ℚ. -/
def wordQ (s : List Bool) : Elem ℚ := ⟨3 ^ order s, 2 ^ s.length, rho s⟩

/-- Its split-complex part 3^n e₊ + 2^L e₋. -/
def splitQ (s : List Bool) : Elem ℚ := ⟨3 ^ order s, 2 ^ s.length, 0⟩

/-- The translation 1 + x ε. -/
def tr (x : ℚ) : Elem ℚ := ⟨1, 1, x⟩

theorem tr_mul_tr (x y : ℚ) : mul (tr x) (tr y) = tr (x + y) := by
  ext <;> simp [mul, tr]; ring

/-- The word is its split-complex part conjugated by 1 + x* ε, x* = rho/(2^L - 3^n). -/
theorem cycle_conj (s : List Bool) (h : (2 : ℚ) ^ s.length ≠ 3 ^ order s) :
    wordQ s = mul (tr (rho s / (2 ^ s.length - 3 ^ order s)))
      (mul (splitQ s) (tr (-(rho s / (2 ^ s.length - 3 ^ order s))))) := by
  have hd : (2 : ℚ) ^ s.length - 3 ^ order s ≠ 0 := sub_ne_zero.mpr h
  ext <;> simp [wordQ, splitQ, mul, tr]
  field_simp
  ring

/-- Conjugated by the translation of x, the word is D - (d x - rho) ε. -/
theorem start_conj (s : List Bool) (x : ℚ) :
    mul (tr (-x)) (mul (wordQ s) (tr x))
      = ⟨3 ^ order s, 2 ^ s.length, -((2 ^ s.length - 3 ^ order s) * x - rho s)⟩ := by
  ext <;> simp [wordQ, mul, tr]
  ring

/-- A start x of s: W (1 + x ε) = (1 + T^L(x) ε) D. -/
theorem intertwine (s : List Bool) (x : ℕ) (hx : tBits x s.length = s) :
    mul (wordQ s) (tr x) = mul (tr (tStep^[s.length] x)) (splitQ s) := by
  have hN := tStep_iterate_nForm s.length x
  rw [hx] at hN
  have hQ : (2 : ℚ) ^ s.length * (tStep^[s.length] x : ℚ)
      = 3 ^ order s * (x : ℚ) + rho s := by exact_mod_cast hN
  ext <;> simp [wordQ, splitQ, mul, tr]
  linarith

/-- A start x of s drops at the end of s exactly when the ε coefficient of the word
    conjugated by 1 + x ε is negative. -/
theorem drop_iff_conj (s : List Bool) (x : ℕ) (hx : tBits x s.length = s) :
    tStep^[s.length] x < x ↔ (mul (tr (-(x : ℚ))) (mul (wordQ s) (tr x))).r < 0 := by
  have hN := tStep_iterate_nForm s.length x
  rw [hx] at hN
  have hQ : (2 : ℚ) ^ s.length * (tStep^[s.length] x : ℚ)
      = 3 ^ order s * (x : ℚ) + rho s := by exact_mod_cast hN
  rw [start_conj]
  simp only
  have h2 : (0 : ℚ) < 2 ^ s.length := by positivity
  have key : -(((2 : ℚ) ^ s.length - 3 ^ order s) * x - rho s)
      = 2 ^ s.length * ((tStep^[s.length] x : ℚ) - x) := by linarith
  rw [key]
  constructor
  · intro h
    have : ((tStep^[s.length] x : ℕ) : ℚ) < x := by exact_mod_cast h
    nlinarith
  · intro h
    have : ((tStep^[s.length] x : ℕ) : ℚ) < x := by
      by_contra hc
      exact absurd h (not_lt.mpr (by nlinarith [not_lt.mp hc]))
    exact_mod_cast this

end AcceleratedCollatz.WordAlgebra
