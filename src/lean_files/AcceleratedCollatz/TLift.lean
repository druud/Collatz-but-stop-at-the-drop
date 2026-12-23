-- SPDX-License-Identifier: MIT
import AcceleratedCollatz.TLateness
import Mathlib.Tactic.LinearCombination

/-!
  The lift of a word (C356, C374). Let w be a word of length L and Order m, c a start with the
  word w and e = 2^L - c - 1 = 3^k e' (the 3-room). Put x = 2^k (2^(L+z) - e') - 1, that is
  x = 2^(L+k+z) - 1 - 2^k e/3^k. Then x has the word 1^k w on its first k + L steps and ends
  them at V = T^L(c) + (3^k 2^z - 1) 3^m (`lift_word`): on the leading run T(y) + 1 =
  (3/2)(y + 1), so T^k(x) = c + (3^k 2^z - 1) 2^L, a start of the class of c. The next z steps
  are even exactly when 2^z | V (the 2-room; `lift_zeros`, `lift_two_room`), and then x has
  the word 1^k w 0^z and ends it at V/2^z; as x < 2^(k+L+z), x is the start of that word below
  2^(k+L+z) (`lift_lt`). With v = T^L(c), V/2^z = 3^(m+k) - (3^m - v)/2^z.
-/

namespace AcceleratedCollatz

/-- tBits y z all even gives 2^z | y. -/
theorem pow_dvd_of_tBits_eq_replicate_false :
    ∀ (z y : ℕ), tBits y z = List.replicate z false → 2 ^ z ∣ y
  | 0, _, _ => by simp
  | z + 1, y, h => by
    simp only [tBits, List.replicate_succ, List.cons.injEq] at h
    have hy : y % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
      · exact h0
      · simp [h1] at h
    have ih := pow_dvd_of_tBits_eq_replicate_false z (tStep y) h.2
    rw [tStep_even _ (by omega)] at ih
    obtain ⟨q, hq⟩ := ih
    refine ⟨q, ?_⟩
    have e2 : y = 2 * (y / 2) := by omega
    rw [e2, hq, pow_succ]
    ring

section
variable (w : List Bool) (c e' k z : ℕ)

/-- The lift's start. -/
def liftStart : ℕ := 2 ^ k * (2 ^ (w.length + z) - e') - 1

/-- The lift's value after 1^k w. -/
def liftValue : ℕ := tStep^[w.length] c + (3 ^ k * 2 ^ z - 1) * 3 ^ order w

theorem lift_e'_lt (he : c + 3 ^ k * e' + 1 = 2 ^ w.length) : e' < 2 ^ (w.length + z) := by
  have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 2 ^ w.length ≤ 2 ^ (w.length + z) := Nat.pow_le_pow_right (by norm_num) (by omega)
  nlinarith

/-- The first k + L steps of the lift's start are 1^k w, and they end at liftValue. -/
theorem lift_word (hw : tBits c w.length = w) (he : c + 3 ^ k * e' + 1 = 2 ^ w.length) :
    tBits (liftStart w e' k z) (k + w.length) = List.replicate k true ++ w ∧
      tStep^[k + w.length] (liftStart w e' k z) = liftValue w c k z := by
  have hlt := lift_e'_lt w c e' k z he
  obtain ⟨u, hu⟩ : ∃ u, u = 2 ^ (w.length + z) - e' := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by omega
  have hx1 : liftStart w e' k z + 1 = 2 ^ k * u := by
    have hpos : 0 < 2 ^ k * u := Nat.mul_pos (by positivity) (by omega)
    simp only [liftStart, ← hu]
    omega
  have hrun := tStep_iterate_odd_run _ k u hx1
  -- the leading run
  have hbits : tBits (liftStart w e' k z) k = List.replicate k true := by
    apply tBits_replicate
    intro i hi
    have := hrun i hi.le
    have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      rw [← pow_succ']; congr 1; omega
    simp only [decide_eq_true_eq]
    rw [h2] at this
    have : tStep^[i] (liftStart w e' k z) + 1 = 2 * (3 ^ i * 2 ^ (k - i - 1) * u) := by
      rw [this]; ring
    omega
  -- after the run: c + (3^k 2^z - 1) 2^L
  have hk := hrun k le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at hk
  have h3z : 1 ≤ 3 ^ k * 2 ^ z := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hmid : tStep^[k] (liftStart w e' k z) = c + 2 ^ w.length * (3 ^ k * 2 ^ z - 1) := by
    have hp : (2 : ℕ) ^ (w.length + z) = 2 ^ w.length * 2 ^ z := pow_add _ _ _
    zify [hlt.le, h3z] at hk he hp ⊢
    rw [hu] at hk
    push_cast [hlt.le] at hk
    rw [hp] at hk
    linear_combination hk - he
  have hs := tStep_iterate_add_pow_mul c (3 ^ k * 2 ^ z - 1) w.length w.length le_rfl
  rw [Nat.sub_self, pow_zero, mul_one, hw] at hs
  refine ⟨?_, ?_⟩
  · rw [tBits_add, hbits, hmid, hs.1]
  · rw [Nat.add_comm, Function.iterate_add_apply, hmid, hs.2, liftValue]
    ring

/-- With the 2-room 2^z | liftValue, the lift's start has the word 1^k w 0^z and ends it at
    liftValue / 2^z. -/
theorem lift_zeros (hw : tBits c w.length = w) (he : c + 3 ^ k * e' + 1 = 2 ^ w.length)
    (hz : 2 ^ z ∣ liftValue w c k z) :
    tBits (liftStart w e' k z) (k + w.length + z) =
        List.replicate k true ++ w ++ List.replicate z false ∧
      tStep^[k + w.length + z] (liftStart w e' k z) = liftValue w c k z / 2 ^ z := by
  obtain ⟨h1, h2⟩ := lift_word w c e' k z hw he
  have hdiv := tStep_iterate_of_pow_dvd _ z hz
  refine ⟨?_, ?_⟩
  · rw [tBits_add, h1, h2]
    congr 1
    apply tBits_replicate
    intro i hi
    rw [hdiv i hi.le, div_pow_even _ i z hi hz]
    rfl
  · rw [Nat.add_comm, Function.iterate_add_apply, h2, hdiv z le_rfl]

/-- The 2-room is needed: if the lift's start has the word 1^k w 0^z, then 2^z | liftValue. -/
theorem lift_two_room (hw : tBits c w.length = w) (he : c + 3 ^ k * e' + 1 = 2 ^ w.length)
    (h : tBits (liftStart w e' k z) (k + w.length + z) =
        List.replicate k true ++ w ++ List.replicate z false) :
    2 ^ z ∣ liftValue w c k z := by
  obtain ⟨h1, h2⟩ := lift_word w c e' k z hw he
  rw [tBits_add, h1, h2] at h
  exact pow_dvd_of_tBits_eq_replicate_false z _ (List.append_cancel_left h)

/-- The lift's start lies below 2^(k + L + z). -/
theorem lift_lt (he : c + 3 ^ k * e' + 1 = 2 ^ w.length) :
    liftStart w e' k z < 2 ^ (k + w.length + z) := by
  have hlt := lift_e'_lt w c e' k z he
  unfold liftStart
  have : 2 ^ k * (2 ^ (w.length + z) - e') ≤ 2 ^ (k + w.length + z) := by
    calc 2 ^ k * (2 ^ (w.length + z) - e') ≤ 2 ^ k * 2 ^ (w.length + z) :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = 2 ^ (k + w.length + z) := by rw [← pow_add]; congr 1; omega
  have : 0 < 2 ^ k * (2 ^ (w.length + z) - e') := by
    apply Nat.mul_pos (by positivity); omega
  omega

end

end AcceleratedCollatz
