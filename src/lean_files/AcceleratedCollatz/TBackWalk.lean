-- SPDX-License-Identifier: MIT
import AcceleratedCollatz.TPrefixBlockMod3
import AcceleratedCollatz.TTerras
import AcceleratedCollatz.TWidth

/-!
  The back walk (C226, 1 Dec 2026): a word is built from its end, one letter at a time put in
  front, and its class id c(s) and its end value N(s) = T^|s|(c(s)) follow along.

  * letter 0: c(0B) = 2 c(B) and N(0B) = N(B) (`classId_cons_false`,
    `tStep_iterate_classId_cons_false`);
  * letter 1: T(c(1B)) = c(B) + t 2^|B| with t = `backDigit B` ≤ 2, the least t for which
    this is 2 (mod 3) (`tStep_classId_cons_eq`), and N(1B) = N(B) + t 3^(order B)
    (`tStep_iterate_classId_cons_true`).

  From the empty word (c = N = 1): N(s) = 1 + `backSum s`, where `backSum s` has the digit
  t of each letter 1 at the place 3^(order of what follows it), so it is a base-3 numeral with
  order s digits (`tStep_iterate_classId_eq`, `backSum_lt`), and 1 ≤ N(s) ≤ 3^(order s).
  With 2^|s| N(s) = 3^(order s) c(s) + rho(s), the class drop rho(s) < d(s) c(s) reads
  N(s) < c(s) (`classDrop_iff`), so ClassDrops is: N(s) < c(s) for every admissible s with
  c(s) > 1 (`classDrops_iff_backWalk`); a word with c(s) > 3^(order s) drops at its class id
  (`classDrop_of_three_pow_lt`).
-/

namespace AcceleratedCollatz

theorem classId_nil : classId [] = 1 := by
  have h1 := classId_pos ([] : List Bool)
  have h2 := classId_le ([] : List Bool)
  simp only [List.length_nil, pow_zero] at h2
  omega

/-- Letter 0 in front doubles the class id. -/
theorem classId_cons_false (B : List Bool) : classId (false :: B) = 2 * classId B := by
  have h0 := classId_pos B
  have hle := classId_le B
  refine (classId_unique (false :: B) (2 * classId B) (by omega) ?_ ?_).symm
  · rw [List.length_cons, pow_succ]
    omega
  · rw [List.length_cons, tBits, tStep_even _ (by omega), Nat.mul_div_cancel_left _ (by norm_num),
      tBits_classId]
    simp

/-- The lift x + t 2^m runs m steps like x, ending t 3^o higher. -/
theorem tStep_iterate_add_mul_pow (x m t : ℕ) :
    tStep^[m] (x + t * 2 ^ m) = tStep^[m] x + t * 3 ^ order (tBits x m) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hc : tBits (x + t * 2 ^ m) m = tBits x m := tBits_congr _ _ _ (by simp [Nat.ModEq])
    have h := tStep_iterate_add_pow (x + t * 2 ^ m) m
    rw [hc, ih] at h
    rw [show x + (t + 1) * 2 ^ m = 2 ^ m + (x + t * 2 ^ m) by ring, h]
    ring

/-- Letter 0 in front: the end value stays. -/
theorem tStep_iterate_classId_cons_false (B : List Bool) :
    tStep^[B.length + 1] (classId (false :: B)) = tStep^[B.length] (classId B) := by
  rw [Function.iterate_succ_apply, classId_cons_false, tStep_even _ (by omega),
    Nat.mul_div_cancel_left _ (by norm_num)]

/-- The digit of a letter 1 put in front of B: T(c(1B)) = c(B) + t 2^|B|. -/
noncomputable def backDigit (B : List Bool) : ℕ :=
  (tStep (classId (true :: B)) - classId B) / 2 ^ B.length

theorem tStep_classId_cons_backDigit (B : List Bool) :
    tStep (classId (true :: B)) = classId B + backDigit B * 2 ^ B.length ∧ backDigit B ≤ 2 := by
  obtain ⟨t, ht, he, -⟩ := tStep_classId_cons_eq B
  have hb : backDigit B = t := by
    rw [backDigit, he, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by positivity)]
  rw [hb]
  exact ⟨he, ht⟩

/-- Letter 1 in front: the end value goes up by t 3^(order B). -/
theorem tStep_iterate_classId_cons_true (B : List Bool) :
    tStep^[B.length + 1] (classId (true :: B)) =
      tStep^[B.length] (classId B) + backDigit B * 3 ^ order B := by
  rw [Function.iterate_succ_apply, (tStep_classId_cons_backDigit B).1,
    tStep_iterate_add_mul_pow, tBits_classId]

/-- The digits of the back walk at their places: t at 3^(order of what follows). -/
noncomputable def backSum : List Bool → ℕ
  | [] => 0
  | false :: B => backSum B
  | true :: B => backSum B + backDigit B * 3 ^ order B

/-- N(s) = 1 + backSum s. -/
theorem tStep_iterate_classId_eq : ∀ s : List Bool,
    tStep^[s.length] (classId s) = 1 + backSum s
  | [] => by simp [classId_nil, backSum]
  | false :: B => by
    rw [List.length_cons, tStep_iterate_classId_cons_false, tStep_iterate_classId_eq B, backSum]
  | true :: B => by
    rw [List.length_cons, tStep_iterate_classId_cons_true, tStep_iterate_classId_eq B, backSum]
    ring

/-- backSum s is a base-3 numeral with order s digits. -/
theorem backSum_lt : ∀ s : List Bool, backSum s < 3 ^ order s
  | [] => by simp [backSum, order]
  | false :: B => by
    rw [backSum, order_cons]
    simpa using backSum_lt B
  | true :: B => by
    have h := backSum_lt B
    have ht := (tStep_classId_cons_backDigit B).2
    simp only [backSum, order_cons, ↓reduceIte, pow_succ]
    nlinarith

/-- 1 ≤ N(s) ≤ 3^(order s). -/
theorem tStep_iterate_classId_le (s : List Bool) :
    tStep^[s.length] (classId s) ≤ 3 ^ order s := by
  rw [tStep_iterate_classId_eq]
  have := backSum_lt s
  omega

/-- The class drop rho(s) < d(s) c(s) is the drop N(s) < c(s). -/
theorem classDrop_iff (s : List Bool) (h : 3 ^ order s ≤ 2 ^ s.length) :
    rho s < d_23 s * classId s ↔ tStep^[s.length] (classId s) < classId s := by
  have hN := tStep_iterate_nForm s.length (classId s)
  rw [tBits_classId] at hN
  have hd : d_23 s * classId s + 3 ^ order s * classId s = 2 ^ s.length * classId s := by
    simp only [d_23]
    rw [← Nat.add_mul, Nat.sub_add_cancel h]
  have hA : 0 < 2 ^ s.length := by positivity
  have hm := Nat.mul_lt_mul_left hA (b := tStep^[s.length] (classId s)) (c := classId s)
  rw [← hm]
  generalize 2 ^ s.length * tStep^[s.length] (classId s) = a at hN ⊢
  generalize 2 ^ s.length * classId s = b at hd ⊢
  generalize 3 ^ order s * classId s = e at hN hd
  omega

/-- ClassDrops in back-walk form: N(s) < c(s) for every admissible s with c(s) > 1. -/
theorem classDrops_iff_backWalk :
    ClassDrops ↔ ∀ s, Admissible s → 1 < classId s → 1 + backSum s < classId s := by
  refine forall_congr' fun s => forall_congr' fun hA => forall_congr' fun _ => ?_
  have h := (seqProduct_lt_one_iff s).mp hA.lt_one
  rw [classDrop_iff s h.le, tStep_iterate_classId_eq]

/-- A word whose class id exceeds 3^(order s) drops at its class id. -/
theorem classDrop_of_three_pow_lt (s : List Bool) (hA : Admissible s)
    (hc : 3 ^ order s < classId s) : rho s < d_23 s * classId s := by
  have h := (seqProduct_lt_one_iff s).mp hA.lt_one
  rw [classDrop_iff s h.le]
  exact (tStep_iterate_classId_le s).trans_lt hc

-- The word 1 1 0 0 (class id 3, Order 2): T^4(3) = 2 = 1 + backSum, below 3.
example : classId [true, true, false, false] = 3 := by
  have := classId_unique [true, true, false, false] 3 (by norm_num) (by norm_num) (by decide)
  exact this.symm

end AcceleratedCollatz
