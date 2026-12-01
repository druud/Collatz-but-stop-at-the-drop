-- SPDX-License-Identifier: MIT
import AcceleratedCollatz.Zeta.TNoDropLower

/-!
  The mass of the blocks, in integers (C212; zeta paper, Theorem thm:nodrop, lower bound).

  The proof spreads a mass evenly over the words Y: a run of t ones, then blocks of ℓ = a + b
  letters with a ones each; at length t + ℓ n each of the C^n words of `runBlockSet t a b n`
  (C = C(ℓ, a)) gets C^(-n). Its counting core, in natural numbers:

  * a word p of length at least t + ℓ m is a prefix of at most C^d words of
    `runBlockSet t a b (m + d)` (`card_prefix_runBlockSet_le`): its mass is at most C^(-m);
  * if moreover |p| = k < t + ℓ (m + 1), then count^ℓ · C^k ≤ C^(t+ℓ) · C^(ℓ (m + d))
    (`card_prefix_pow_mul_le`): with s = log2 C/ℓ this reads μ(U) ≤ 2^(s (t+ℓ)) (2^(-k))^s for
    the class U of p (diameter 2^(-k)), the hypothesis of the mass distribution principle.

  The words after the first t + ℓ m letters are themselves blocks (`drop_mem_runBlockSet`), and a
  word with prefix p is fixed by its first t + ℓ m letters, which are those of p.
  The step from these counts to Hausdorff dimension (a measure on ℤ₂) is not formalized.
-/

namespace AcceleratedCollatz

open Finset

/-- After t + ℓ m letters, a word of `runBlockSet t a b (m + d)` goes on with d blocks. -/
theorem drop_mem_runBlockSet {t a b m : ℕ} : ∀ {d : ℕ} {l : List Bool},
    l ∈ runBlockSet t a b (m + d) → l.drop (t + (a + b) * m) ∈ runBlockSet 0 a b d
  | 0, l, h => by
    have hl := length_of_mem_runBlockSet h
    rw [Nat.add_zero] at hl
    simp [runBlockSet, List.drop_eq_nil_of_le hl.le]
  | d + 1, l, h => by
    rw [← Nat.add_assoc, runBlockSet] at h
    simp only [mem_image, mem_product] at h
    obtain ⟨⟨w, B⟩, ⟨hw, hB⟩, rfl⟩ := h
    have hwl : t + (a + b) * m ≤ w.length := by
      rw [length_of_mem_runBlockSet hw]; nlinarith
    rw [List.drop_append_of_le_length hwl, runBlockSet]
    exact mem_image.mpr ⟨(_, B), mem_product.mpr ⟨drop_mem_runBlockSet hw, hB⟩, rfl⟩

/-- A word p of length at least t + ℓ m is a prefix of at most C(ℓ, a)^d words of
  `runBlockSet t a b (m + d)`: the mass of its class is at most C^(-m). -/
theorem card_prefix_runBlockSet_le {t a b m d : ℕ} {p : List Bool}
    (hp : t + (a + b) * m ≤ p.length) :
    ((runBlockSet t a b (m + d)).filter (fun l => p <+: l)).card ≤ (a + b).choose a ^ d := by
  rw [← card_runBlockSet 0 a b d]
  apply card_le_card_of_injOn (fun l => l.drop (t + (a + b) * m))
  · intro l hl
    exact drop_mem_runBlockSet (mem_filter.mp hl).1
  · intro l hl l' hl' he
    simp only [coe_filter, Set.mem_ofPred_eq] at hl hl'
    have key : ∀ x : List Bool, p <+: x →
        x.take (t + (a + b) * m) = p.take (t + (a + b) * m) := by
      intro x hx
      rw [List.prefix_iff_eq_take.mp hx, List.take_take, Nat.min_eq_left hp]
    rw [← List.take_append_drop (t + (a + b) * m) l,
      ← List.take_append_drop (t + (a + b) * m) l', key l hl.2, key l' hl'.2]
    exact congrArg _ he

/-- The hypothesis of the mass distribution principle, raised to the power ℓ = a + b: for a word p
  of length k with t + ℓ m ≤ k < t + ℓ (m + 1), count^ℓ · C^k ≤ C^(t+ℓ) · C^(ℓ (m + d)), where count
  is the number of words of `runBlockSet t a b (m + d)` with prefix p and C = C(ℓ, a). -/
theorem card_prefix_pow_mul_le {t a b m d : ℕ} {p : List Bool}
    (hp : t + (a + b) * m ≤ p.length) (hk : p.length < t + (a + b) * (m + 1)) :
    ((runBlockSet t a b (m + d)).filter (fun l => p <+: l)).card ^ (a + b) *
      (a + b).choose a ^ p.length ≤
      (a + b).choose a ^ (t + (a + b)) * (a + b).choose a ^ ((a + b) * (m + d)) := by
  have hC : 1 ≤ (a + b).choose a := Nat.choose_pos (Nat.le_add_right a b)
  calc ((runBlockSet t a b (m + d)).filter (fun l => p <+: l)).card ^ (a + b) *
        (a + b).choose a ^ p.length
      ≤ ((a + b).choose a ^ d) ^ (a + b) * (a + b).choose a ^ (t + (a + b) + (a + b) * m) := by
        gcongr
        · exact card_prefix_runBlockSet_le hp
        · rw [Nat.mul_succ] at hk; omega
    _ = (a + b).choose a ^ (t + (a + b)) * (a + b).choose a ^ ((a + b) * (m + d)) := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

-- An example: [1,1,0,1] (t = 1, one block 101 of a = 2, b = 1) is a prefix of at most 3 words of
-- length 7.
example : ((runBlockSet 1 2 1 2).filter (fun l => [true, true, false, true] <+: l)).card ≤
    (2 + 1).choose 2 ^ 1 := card_prefix_runBlockSet_le (m := 1) (d := 1) (by decide)

end AcceleratedCollatz
