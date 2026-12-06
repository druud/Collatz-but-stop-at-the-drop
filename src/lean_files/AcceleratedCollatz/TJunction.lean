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
  * With rho1 = Σ_(m ≤ h) q^(h-m) 2^(k m) (k 0 = 0) and rho2 = Σ_(m ≤ h-2) q^(h-2-m) 2^(k' m), a
    cycle has rho1 - q rho2 = j P, P = 2^b + q^h. `junction_mod_q`: j 2^b = 2^(k h) mod q, so
    j = 2^(-t) mod q, t = b - k h. `junction_parity`: j is even exactly when the second half
    starts odd (k' 0 = 0). `junction_mod_four`: at q = 3 an odd j (k 1 = 1 and the even start
    k' 0 = 1 forced) is 1 mod 4.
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

/-! The junction congruences, from the halves' sums. -/

/-- The first half: rho1 = Σ_(m ≤ h) q^(h-m) 2^(k m). -/
def rho1 (q : ℤ) (h : ℕ) (k : ℕ → ℕ) : ℤ := ∑ m ∈ Finset.range (h + 1), q ^ (h - m) * 2 ^ k m

/-- The second half: rho2 = Σ_(m ≤ h-2) q^(h-2-m) 2^(k' m). -/
def rho2 (q : ℤ) (h : ℕ) (k' : ℕ → ℕ) : ℤ := ∑ m ∈ Finset.range (h - 1), q ^ (h - 2 - m) * 2 ^ k' m

/-- The mod q rule: j 2^b = 2^(k h) mod q. -/
theorem junction_mod_q (q j : ℤ) (h b : ℕ) (k k' : ℕ → ℕ) (hh : 1 ≤ h)
    (hc : rho1 q h k - q * rho2 q h k' = j * (2 ^ b + q ^ h)) :
    q ∣ j * 2 ^ b - 2 ^ k h := by
  have hs : rho1 q h k = (∑ m ∈ Finset.range h, q ^ (h - m) * 2 ^ k m) + 2 ^ k h := by
    rw [rho1, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
  have hd : q ∣ ∑ m ∈ Finset.range h, q ^ (h - m) * 2 ^ k m := by
    apply Finset.dvd_sum
    intro m hm
    have : h - m ≠ 0 := by have := Finset.mem_range.mp hm; omega
    exact Dvd.dvd.mul_right (dvd_pow_self q this) _
  have hq : q ∣ q ^ h := dvd_pow_self q (by omega)
  have : j * 2 ^ b - 2 ^ k h
      = (∑ m ∈ Finset.range h, q ^ (h - m) * 2 ^ k m) - q * rho2 q h k' - j * q ^ h := by
    rw [hs] at hc; linear_combination -hc
  rw [this]
  exact dvd_sub (dvd_sub hd (dvd_mul_right q _)) (Dvd.dvd.mul_left hq j)

/-- The parity rule: with k 0 = 0 < k 1 < .. and k' increasing, j is even exactly when the
  second half starts odd (k' 0 = 0). -/
theorem junction_parity (q j : ℤ) (h b : ℕ) (k k' : ℕ → ℕ) (hq : Odd q) (hh : 2 ≤ h)
    (hb : 1 ≤ b)
    (hk0 : k 0 = 0) (hk : ∀ m, 1 ≤ m → 1 ≤ k m) (hk' : ∀ m, 1 ≤ m → 1 ≤ k' m)
    (hc : rho1 q h k - q * rho2 q h k' = j * (2 ^ b + q ^ h)) :
    Even j ↔ k' 0 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 2 := ⟨h - 2, by omega⟩
  have h1 : ∃ X, rho1 q (n + 2) k = q ^ (n + 2) + 2 * X := by
    have hd : (2 : ℤ) ∣ ∑ m ∈ Finset.range (n + 2), q ^ (n + 2 - (m + 1)) * 2 ^ k (m + 1) := by
      apply Finset.dvd_sum; intro m _
      exact Dvd.dvd.mul_left (dvd_pow_self 2 (by have := hk (m + 1) (by omega); omega)) _
    obtain ⟨X, hX⟩ := hd
    refine ⟨X, ?_⟩
    rw [rho1, Finset.sum_range_succ', hX, hk0]; simp; ring
  have h2 : ∃ Y, rho2 q (n + 2) k' = q ^ n * 2 ^ k' 0 + 2 * Y := by
    have hd : (2 : ℤ) ∣ ∑ m ∈ Finset.range n, q ^ (n + 2 - 2 - (m + 1)) * 2 ^ k' (m + 1) := by
      apply Finset.dvd_sum; intro m _
      exact Dvd.dvd.mul_left (dvd_pow_self 2 (by have := hk' (m + 1) (by omega); omega)) _
    obtain ⟨Y, hY⟩ := hd
    refine ⟨Y, ?_⟩
    rw [rho2, show n + 2 - 1 = n + 1 by omega, Finset.sum_range_succ', hY]; simp; ring
  obtain ⟨X, hX⟩ := h1
  obtain ⟨Y, hY⟩ := h2
  rw [hX, hY] at hc
  have hP : Odd ((2 : ℤ) ^ b + q ^ (n + 2)) := by
    have : Even ((2 : ℤ) ^ b) := (Int.even_pow' (by omega)).mpr even_two
    exact this.add_odd (hq.pow)
  have hj : Even j ↔ Even (j * (2 ^ b + q ^ (n + 2))) := by
    rw [Int.even_mul]; constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · exact absurd h (Int.not_even_iff_odd.mpr hP)
  rw [hj, ← hc]
  have hqn : Odd (q ^ n) := hq.pow
  rcases Nat.eq_zero_or_pos (k' 0) with h0 | h0
  · simp only [h0, pow_zero, mul_one, iff_true]
    have : q ^ (n + 2) + 2 * X - q * (q ^ n + 2 * Y)
        = q ^ n * q * (q - 1) + 2 * (X - q * Y) := by ring
    rw [this]
    apply Even.add _ (even_two_mul _)
    exact Even.mul_left (hq.sub_odd odd_one) _
  · simp only [show k' 0 ≠ 0 by omega, iff_false]
    rw [Int.not_even_iff_odd]
    obtain ⟨c, hc'⟩ : ∃ c, k' 0 = c + 1 := ⟨k' 0 - 1, by omega⟩
    have : q ^ (n + 2) + 2 * X - q * (q ^ n * 2 ^ k' 0 + 2 * Y)
        = q ^ (n + 2) + 2 * (X - q * Y - q * q ^ n * 2 ^ c) := by rw [hc']; ring
    rw [this]
    exact hq.pow.add_even (even_two_mul _)

/-- At q = 3: an odd j comes with k 1 = 1 and k' 0 = 1 (the even start at bit b), and then
  j = 1 mod 4. -/
theorem junction_mod_four (j : ℤ) (h b : ℕ) (k k' : ℕ → ℕ) (hh : 2 ≤ h) (hb : 2 ≤ b)
    (hk0 : k 0 = 0) (hk1 : k 1 = 1) (hk : ∀ m, 2 ≤ m → 2 ≤ k m) (hk'0 : k' 0 = 1)
    (hk' : ∀ m, 1 ≤ m → 2 ≤ k' m)
    (hc : rho1 3 h k - 3 * rho2 3 h k' = j * (2 ^ b + 3 ^ h)) :
    (4 : ℤ) ∣ j - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 2 := ⟨h - 2, by omega⟩
  obtain ⟨X, hX⟩ : (4 : ℤ) ∣
      ∑ m ∈ Finset.range (n + 1), (3 : ℤ) ^ (n + 2 - (m + 1 + 1)) * 2 ^ k (m + 1 + 1) := by
    apply Finset.dvd_sum; intro m _
    have := hk (m + 1 + 1) (by omega)
    exact Dvd.dvd.mul_left (by
      rw [show k (m + 1 + 1) = 2 + (k (m + 1 + 1) - 2) by omega, pow_add]
      exact Dvd.dvd.mul_right (by norm_num) _) _
  obtain ⟨Y, hY⟩ : (4 : ℤ) ∣
      ∑ m ∈ Finset.range n, (3 : ℤ) ^ (n + 2 - 2 - (m + 1)) * 2 ^ k' (m + 1) := by
    apply Finset.dvd_sum; intro m _
    have := hk' (m + 1) (by omega)
    exact Dvd.dvd.mul_left (by
      rw [show k' (m + 1) = 2 + (k' (m + 1) - 2) by omega, pow_add]
      exact Dvd.dvd.mul_right (by norm_num) _) _
  have e1 : rho1 3 (n + 2) k = 3 ^ (n + 2) + 3 ^ (n + 1) * 2 + 4 * X := by
    rw [rho1, Finset.sum_range_succ', Finset.sum_range_succ', hX, hk0, hk1]; simp; ring
  have e2 : rho2 3 (n + 2) k' = 3 ^ n * 2 + 4 * Y := by
    rw [rho2, show n + 2 - 1 = n + 1 by omega, Finset.sum_range_succ', hY, hk'0]; simp; ring
  rw [e1, e2] at hc
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
  have key : (4 : ℤ) ∣ (j - 1) * 3 ^ (n + 2) := ⟨X - 3 * Y - j * 2 ^ c, by linear_combination -hc⟩
  have hcop : IsCoprime (4 : ℤ) (3 ^ (n + 2)) := by
    apply IsCoprime.pow_right; exact ⟨1, -1, by norm_num⟩
  exact hcop.dvd_of_dvd_mul_right key

end AcceleratedCollatz.Junction
