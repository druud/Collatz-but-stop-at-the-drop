-- SPDX-License-Identifier: MIT
import AcceleratedCollatz.TDrop

/-!
  How late a start that does not drop at its word drops (C350). Let x ≥ 1 have the admissible
  word s of length L, and let its word end at T^L(x) = x + 2^t g' (a gain 2^t g'). The first t
  steps of x + 2^t g' are those of x, and T^j(x + 2^t g') = T^j(x) + 3^(o_j) 2^(t-j) g' for
  j ≤ t, o_j the odd steps among them (`tStep_iterate_add_pow_mul`). So x does not fall below
  itself up to step L + t (`le_tStep_iterate_of_gain`): with t = v2 of the gain, the drop comes
  at step L + t + 1 at the earliest, and it comes there exactly when T^t(x) is odd and
  T^t(x) + 3^(o_t) g' < 2x, g' odd (`tStep_iterate_gain_lt_iff`).
-/

namespace AcceleratedCollatz

/-- For j ≤ t the first j steps of x + 2^t g' are those of x, and
    T^j(x + 2^t g') = T^j(x) + 3^(o_j) 2^(t-j) g'. -/
theorem tStep_iterate_add_pow_mul (x g' t j : ℕ) (hj : j ≤ t) :
    tBits (x + 2 ^ t * g') j = tBits x j ∧
      tStep^[j] (x + 2 ^ t * g') =
        tStep^[j] x + 3 ^ order (tBits x j) * 2 ^ (t - j) * g' := by
  have ht : 2 ^ t = 2 ^ j * 2 ^ (t - j) := by rw [← pow_add]; congr 1; omega
  have hN := tStep_iterate_nForm j x
  have hb : tBits (x + 2 ^ t * g') j = tBits x j := by
    have h := (tBits_eq_iff (tBits x j) (x + 2 ^ t * g')).mpr
    rw [length_tBits] at h
    apply h
    have e : 3 ^ order (tBits x j) * (x + 2 ^ t * g') + rho (tBits x j) =
        2 ^ j * (tStep^[j] x + 3 ^ order (tBits x j) * 2 ^ (t - j) * g') := by
      rw [ht]; linarith [hN]
    rw [e]
    exact dvd_mul_right _ _
  refine ⟨hb, ?_⟩
  have hN' := tStep_iterate_nForm j (x + 2 ^ t * g')
  rw [hb] at hN'
  have hp : 0 < 2 ^ j := by positivity
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [hN', ht]
  linarith [hN]

/-- A start x ≥ 1 with the admissible word s whose word ends at x + 2^t g' does not fall
    below itself up to step |s| + t. -/
theorem le_tStep_iterate_of_gain {s : List Bool} {x g' t : ℕ} (hA : Admissible s)
    (hs : tBits x s.length = s) (hx : 0 < x) (hg : tStep^[s.length] x = x + 2 ^ t * g') :
    ∀ j ≤ s.length + t, x ≤ tStep^[j] x := by
  have hL : 0 < s.length := by
    rcases s with _ | ⟨b, l⟩
    · exact absurd hA.lt_one (by simp [seqProduct])
    · simp
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases Nat.lt_or_ge j s.length with hlt | hge
    · rcases Nat.eq_zero_or_pos j with h0 | hpos
      · simp [h0]
      · exact (no_drop_before (s := s) (x := x) hA hs hx j hpos hlt).le
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hge
      have hi : i ≤ t := by omega
      rw [Nat.add_comm, Function.iterate_add_apply, hg, (tStep_iterate_add_pow_mul x g' t i hi).2]
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; simp
      · exact le_trans (ih i (by omega) (by omega)) (Nat.le_add_right _ _)

/-- The drop at step |s| + t + 1, for an odd g': it comes exactly when T^t(x) is odd and
    T^t(x) + 3^(o_t) g' < 2x. -/
theorem tStep_iterate_gain_lt_iff {s : List Bool} {x g' t : ℕ} (hA : Admissible s)
    (hs : tBits x s.length = s) (hx : 0 < x) (hg : tStep^[s.length] x = x + 2 ^ t * g')
    (hodd : g' % 2 = 1) :
    tStep^[s.length + t + 1] x < x ↔
      tStep^[t] x % 2 = 1 ∧ tStep^[t] x + 3 ^ order (tBits x t) * g' < 2 * x := by
  have hle := le_tStep_iterate_of_gain hA hs hx hg t (by omega)
  have e : tStep^[s.length + t + 1] x =
      tStep (tStep^[t] x + 3 ^ order (tBits x t) * g') := by
    rw [Function.iterate_succ_apply', Nat.add_comm s.length t, Function.iterate_add_apply, hg,
      (tStep_iterate_add_pow_mul x g' t t le_rfl).2, Nat.sub_self, pow_zero, mul_one]
  have h3 : 3 ^ order (tBits x t) * g' % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, hodd]; norm_num
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one (tStep^[t] x) with h | h
  · have hy : (tStep^[t] x + 3 ^ order (tBits x t) * g') % 2 = 1 := by omega
    rw [tStep_odd _ hy]
    constructor
    · intro hc; omega
    · intro hc; omega
  · have hy : (tStep^[t] x + 3 ^ order (tBits x t) * g') % 2 ≠ 1 := by omega
    rw [tStep_even _ hy]
    constructor
    · intro hc; exact ⟨h, by omega⟩
    · intro hc; omega

end AcceleratedCollatz
