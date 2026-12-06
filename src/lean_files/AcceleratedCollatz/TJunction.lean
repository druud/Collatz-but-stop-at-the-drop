-- SPDX-License-Identifier: MIT
import Mathlib.Tactic

/-!
  The junction of an e = 1 cycle (C297), for the map y ↦ (q y + A)/2 (y odd), y/2 (y even),
  q and A odd. On a ray double the cycle splits at bit b into two halves, Y at bit 0 and
  Y_b = q Y + j A at bit b (j the defect).

  * `run_identity`: (q - 2) Y_b + A = q ((q - 2) Y + A) + ((q - 2) j - (q - 1)) A; u = (q - 2) y + A
    goes to q u / 2 on an odd step, so for q = 3 (j = 2: Y_b + A = 3 (Y + A)) j = 2 carries the
    first odd run over to the second half.
  * `no_merge`: on a cycle, no odd point Y has T^b(Y) = q Y + A (it would give T(Y) = T(T^b(Y)),
    two cycle points with one image). So j ≠ 1 for every q.
  * `step_oo`, `step_ee`, `step_eo`, `step_oe`: the half-shift automaton. With
    Y' = α Y + β A (Y' the point b steps later), one step of both points gives
    Y'' = α' T(Y) + β' A, for the four parity pairs.
  * `j_two_run`, `j_two_even`: at q = 3, j = 2, both runs keep (3, 2); the first even step gives
    (3, 1), where an odd Y would merge (`no_merge`). Hence k_r ≥ r + 2, and
    `two_pow_add_two_le_three_pow_iff` (2^(r+2) ≤ 3^r iff r ≥ 4) against the wall 2^(k_r) ≤ 3^r
    forces r ≥ 4.
  * `twisted_conj_iff`: in the affine group over ℚ, with H(y) = q y + j A, g₁ (the first half)
    and g₂ (the second half), slope g₁ = q² slope g₂ and g₁(Y) = H(Y): Y is on the cycle,
    g₂(H(Y)) = Y, exactly when g₁ = H ∘ g₂ ∘ H.
-/

namespace AcceleratedCollatz.Junction

/-- The map: (q y + A)/2 on odd y, y/2 on even y. -/
def T (q A : ℤ) (y : ℤ) : ℤ := if y % 2 = 1 then (q * y + A) / 2 else y / 2

theorem run_identity (q Y A j : ℤ) :
    (q - 2) * (q * Y + j * A) + A = q * ((q - 2) * Y + A) + ((q - 2) * j - (q - 1)) * A := by
  ring

/-- No merge: an odd cycle point Y never has T^b(Y) = q Y + A. -/
theorem no_merge (q A Y : ℤ) (N b : ℕ) (hq : q % 2 = 1) (hA : A % 2 = 1) (hY : Y % 2 = 1)
    (hN : 1 ≤ N) (hcyc : (T q A)^[N] Y = Y) (hb : (T q A)^[b] Y = q * Y + A) : False := by
  obtain ⟨Yb, hYb⟩ : ∃ Yb, Yb = q * Y + A := ⟨_, rfl⟩
  rw [← hYb] at hb
  have hev : Yb % 2 = 0 := by
    rw [hYb, Int.add_emod, Int.mul_emod, hq, hY, hA]; norm_num
  have hT : T q A Y = T q A Yb := by
    have e1 : T q A Y = (q * Y + A) / 2 := by simp [T, hY]
    have e2 : T q A Yb = Yb / 2 := by simp [T, hev]
    rw [e1, e2, hYb]
  have hcb : (T q A)^[N] Yb = Yb := by
    rw [← hb, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hcyc]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h1 : Y = (T q A)^[M] (T q A Y) := by rw [← Function.iterate_succ_apply, hcyc]
  have h2 : Yb = (T q A)^[M] (T q A Yb) := by rw [← Function.iterate_succ_apply, hcb]
  have : Y = Yb := by rw [h1, h2, hT]
  rw [this, hev] at hY
  exact absurd hY (by norm_num)

/-- j = 1 is impossible: T^b(Y) = q Y + 1 A for an odd cycle point. -/
theorem j_ne_one (q A Y : ℤ) (N b : ℕ) (hq : q % 2 = 1) (hA : A % 2 = 1) (hY : Y % 2 = 1)
    (hN : 1 ≤ N) (hcyc : (T q A)^[N] Y = Y) (j : ℤ) (hb : (T q A)^[b] Y = q * Y + j * A) :
    j ≠ 1 := by
  rintro rfl
  exact no_merge q A Y N b hq hA hY hN hcyc (by simpa using hb)

/-! The half-shift automaton, over ℚ: O the odd step, E the even step. -/

/-- The odd step (q y + A)/2. -/
def O (q A y : ℚ) : ℚ := (q * y + A) / 2

/-- The even step y/2. -/
def E (y : ℚ) : ℚ := y / 2

theorem step_oo (q A α β Y : ℚ) :
    O q A (α * Y + β * A) = α * O q A Y + ((q * β + 1 - α) / 2) * A := by
  unfold O; ring

theorem step_ee (A α β Y : ℚ) : E (α * Y + β * A) = α * E Y + (β / 2) * A := by
  unfold E; ring

theorem step_eo (q A α β Y : ℚ) :
    O q A (α * Y + β * A) = (q * α) * E Y + ((q * β + 1) / 2) * A := by
  unfold O E; ring

theorem step_oe (q A α β Y : ℚ) (hq : q ≠ 0) :
    E (α * Y + β * A) = (α / q) * O q A Y + ((β - α / q) / 2) * A := by
  unfold O E; field_simp; ring

/-- q = 3, state (3, 2): a step of both odd points keeps (3, 2). -/
theorem j_two_run (A Y : ℚ) : O 3 A (3 * Y + 2 * A) = 3 * O 3 A Y + 2 * A := by
  rw [step_oo]; ring

/-- q = 3, state (3, 2): a step of both even points gives (3, 1). -/
theorem j_two_even (A Y : ℚ) : E (3 * Y + 2 * A) = 3 * E Y + 1 * A := by
  rw [step_ee]; ring

/-- The wall: 2^(r+2) ≤ 3^r exactly when r ≥ 4. -/
theorem two_pow_add_two_le_three_pow_iff (r : ℕ) : 2 ^ (r + 2) ≤ 3 ^ r ↔ 4 ≤ r := by
  constructor
  · intro h
    by_contra hr
    interval_cases r <;> norm_num at h
  · intro hr
    induction r, hr using Nat.le_induction with
    | base => norm_num
    | succ r _ ih =>
      calc 2 ^ (r + 1 + 2) = 2 * 2 ^ (r + 2) := by ring
        _ ≤ 3 * 3 ^ r := by omega
        _ = 3 ^ (r + 1) := by ring

/-! The cycle condition as a twisted conjugacy in the affine group over ℚ. -/

/-- The affine map y ↦ s y + t. -/
@[ext] structure Aff where
  s : ℚ
  t : ℚ

/-- Apply. -/
def Aff.ap (f : Aff) (y : ℚ) : ℚ := f.s * y + f.t

/-- f ∘ g. -/
def Aff.comp (f g : Aff) : Aff := ⟨f.s * g.s, f.s * g.t + f.t⟩

theorem Aff.comp_ap (f g : Aff) (y : ℚ) : (f.comp g).ap y = f.ap (g.ap y) := by
  unfold Aff.comp Aff.ap; ring

/-- The cycle condition g₂(H(Y)) = Y is the twisted conjugacy g₁ = H ∘ g₂ ∘ H, H(y) = q y + j A. -/
theorem twisted_conj_iff (g₁ g₂ : Aff) (q j A Y : ℚ) (hq : q ≠ 0) (hs : g₁.s = q * q * g₂.s)
    (h1 : g₁.ap Y = (Aff.mk q (j * A)).ap Y) :
    g₂.ap ((Aff.mk q (j * A)).ap Y) = Y ↔
      g₁ = (Aff.mk q (j * A)).comp (g₂.comp (Aff.mk q (j * A))) := by
  unfold Aff.ap at *
  constructor
  · intro h2
    ext
    · simp only [Aff.comp]; rw [hs]; ring
    · simp only [Aff.comp]; linear_combination h1 - q * h2 - Y * hs
  · intro hg
    rw [hg] at h1
    simp only [Aff.comp] at h1
    have : q * (g₂.s * (q * Y + j * A) + g₂.t) = q * Y := by linear_combination h1
    exact mul_left_cancel₀ hq this

end AcceleratedCollatz.Junction
