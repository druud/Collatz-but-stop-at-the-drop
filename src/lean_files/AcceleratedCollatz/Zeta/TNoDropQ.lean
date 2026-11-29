-- SPDX-License-Identifier: MIT
import AcceleratedCollatz.Zeta.TNoDropLower

/-!
  The words that never drop, for any multiplier q (C210; zeta paper, Remark rem:nodropq).

  With the level q^o/2^j of a prefix of length j with o ones (q = 3 is the 3x+1 case,
  `noDropCountQ_three`), the counts of Theorem thm:nodrop hold word for word: from above,
  for b ≤ a and q^a ≤ 2^(a+b),

    S_q((a+b) m) · a^(a m) · b^(b m) ≤ (a+b)^((a+b) m)        (`noDropCountQ_mul_le`),

  and from below, for 2^(a+b) < q^a and 2^(t+b) < q^t,

    C(a+b, a)^m ≤ S_q(t + (a+b) m)                            (`choose_pow_le_noDropCountQ`),
    (a+b)^((a+b) m) ≤ ((a+b+1) a^a b^b)^m · S_q(t + (a+b) m)  (`pow_le_mul_noDropCountQ`).

  So nothing but the place of q between the powers of 2 enters: the growth rate is H(1/log2 q)
  both ways whenever 2 < q < 4, and for an integer q that is q = 3 alone.
-/

namespace AcceleratedCollatz

open Finset

/-- Every nonempty prefix has level q^o/2^j above 1. -/
def NoDropQ (q : ℕ) {k : ℕ} (v : Fin k → Bool) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → 2 ^ j < q ^ onesUpTo v j

instance (q : ℕ) {k : ℕ} (v : Fin k → Bool) : Decidable (NoDropQ q v) := by
  unfold NoDropQ; infer_instance

/-- S_q(k): the words of length `k` that never drop for the multiplier q. -/
def noDropCountQ (q k : ℕ) : ℕ := (univ.filter fun v : Fin k → Bool => NoDropQ q v).card

theorem noDropCountQ_three (k : ℕ) : noDropCountQ 3 k = noDropCount k := rfl

theorem le_ones_of_noDropQ {q a b m : ℕ} (hq : 1 < q) (hqa : q ^ a ≤ 2 ^ (a + b))
    {v : Fin ((a + b) * m) → Bool} (hv : NoDropQ q v) : a * m ≤ onesUpTo v ((a + b) * m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  by_contra hlt
  replace hlt := Nat.lt_of_not_le hlt
  rcases Nat.eq_zero_or_pos (a + b) with hab | hab
  · have : a = 0 := by omega
    subst this; simp at hlt
  have hk : 1 ≤ (a + b) * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h1 := hv ((a + b) * m) hk le_rfl
  have h2 : q ^ onesUpTo v ((a + b) * m) < q ^ (a * m) := Nat.pow_lt_pow_right hq hlt
  have h3 : q ^ (a * m) ≤ 2 ^ ((a + b) * m) := by
    rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left hqa m
  omega

/-- From above: `S_q(k) a^(a m) b^(b m) ≤ (a+b)^k` for `k = (a+b) m`, `b ≤ a`, `q^a ≤ 2^(a+b)`. -/
theorem noDropCountQ_mul_le {q a b m : ℕ} (hq : 1 < q) (hba : b ≤ a)
    (hqa : q ^ a ≤ 2 ^ (a + b)) :
    noDropCountQ q ((a + b) * m) * (a ^ (a * m) * b ^ (b * m)) ≤ (a + b) ^ ((a + b) * m) := by
  unfold noDropCountQ
  rw [← sum_weight a b ((a + b) * m), card_eq_sum_ones, sum_mul, one_mul]
  calc ∑ v ∈ univ.filter (fun v : Fin ((a + b) * m) → Bool => NoDropQ q v),
        a ^ (a * m) * b ^ (b * m)
      ≤ ∑ v ∈ univ.filter (fun v : Fin ((a + b) * m) → Bool => NoDropQ q v), weight a b v :=
        sum_le_sum fun v hv => weight_ge hba (le_ones_of_noDropQ hq hqa (mem_filter.mp hv).2)
    _ ≤ ∑ v, weight a b v := sum_le_sum_of_subset (filter_subset _ _)

/-- Every nonempty prefix of a list has level above 1, for the multiplier q. -/
def NoDropLQ (q : ℕ) (l : List Bool) : Prop :=
  ∀ j, 1 ≤ j → j ≤ l.length → 2 ^ j < q ^ order (l.take j)

theorem card_le_noDropCountQ {q k : ℕ} {s : Finset (List Bool)}
    (hs : ∀ l ∈ s, l.length = k ∧ NoDropLQ q l) : s.card ≤ noDropCountQ q k := by
  unfold noDropCountQ
  apply card_le_card_of_injOn (toWord k)
  · intro l hl
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    intro j h1 hj
    rw [onesUpTo_eq_order, ofFn_toWord (hs l hl).1]
    exact (hs l hl).2 j h1 (by rw [(hs l hl).1]; exact hj)
  · intro l hl l' hl' he
    rw [← ofFn_toWord (hs l hl).1, ← ofFn_toWord (hs l' hl').1]
    exact congrArg List.ofFn he

theorem noDropLQ_of_mem_runBlockSet {q t a b : ℕ} (hq : 1 ≤ q) (ht : 2 ^ (t + b) < q ^ t)
    (hab : 2 ^ (a + b) < q ^ a) : ∀ {m : ℕ} {l : List Bool},
    l ∈ runBlockSet t a b m → NoDropLQ q l ∧ 2 ^ (l.length + b) < q ^ order l
  | 0, l, h => by
    simp only [runBlockSet, mem_singleton] at h; subst h
    refine ⟨fun j h1 hj => ?_, by rw [List.length_replicate, order_replicate_true]; exact ht⟩
    rw [List.length_replicate] at hj
    rw [List.take_replicate, min_eq_left hj, order_replicate_true]
    -- 2 < q, as 2^t ≤ 2^(t+b) < q^t
    have hq2 : 2 < q := by
      by_contra hc
      have : q ^ t ≤ 2 ^ t := Nat.pow_le_pow_left (by omega) t
      have : 2 ^ t ≤ 2 ^ (t + b) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact Nat.pow_lt_pow_left hq2 (by omega)
  | m + 1, l, h => by
    simp only [runBlockSet, mem_image, mem_product, mem_wordSet] at h
    obtain ⟨⟨w, B⟩, ⟨hw, hBl, hBo⟩, rfl⟩ := h
    dsimp only at hw hBl hBo ⊢
    obtain ⟨hwd, hwe⟩ := noDropLQ_of_mem_runBlockSet hq ht hab hw
    have hq2 : 2 ≤ q := by
      by_contra hc
      have : q ^ order w ≤ 1 := by
        rw [show q = 1 by omega, one_pow]
      have : 1 ≤ 2 ^ (w.length + b) := Nat.one_le_two_pow
      omega
    refine ⟨fun j h1 hj => ?_, ?_⟩
    · rw [List.length_append] at hj
      rcases Nat.lt_or_ge w.length j with hjw | hjw
      · obtain ⟨r, rfl⟩ : ∃ r, j = w.length + r := ⟨j - w.length, by omega⟩
        rw [List.take_length_add_append, order_append]
        have hsplit := order_append (B.take r) (B.drop r)
        rw [List.take_append_drop] at hsplit
        have hd := order_le_length (B.drop r)
        rw [List.length_drop] at hd
        have hc : r ≤ order (B.take r) + b := by omega
        rcases le_or_gt r b with hrb | hrb
        · calc 2 ^ (w.length + r) ≤ 2 ^ (w.length + b) :=
                Nat.pow_le_pow_right (by norm_num) (by omega)
            _ < q ^ order w := hwe
            _ ≤ q ^ (order w + order (B.take r)) :=
                Nat.pow_le_pow_right hq (by omega)
        · calc 2 ^ (w.length + r) = 2 ^ (w.length + b) * 2 ^ (r - b) := by
                rw [← pow_add]; congr 1; omega
            _ < q ^ order w * q ^ (r - b) :=
                Nat.mul_lt_mul_of_lt_of_le hwe
                  (Nat.pow_le_pow_left hq2 _) (by positivity)
            _ ≤ q ^ (order w + order (B.take r)) := by
                rw [← pow_add]; exact Nat.pow_le_pow_right hq (by omega)
      · rw [List.take_append_of_le_length hjw]
        exact hwd j h1 hjw
    · rw [List.length_append, order_append, hBl, hBo]
      calc 2 ^ (w.length + (a + b) + b) = 2 ^ (w.length + b) * 2 ^ (a + b) := by
            rw [← pow_add]; congr 1; omega
        _ < q ^ order w * q ^ a := Nat.mul_lt_mul'' hwe hab
        _ = q ^ (order w + a) := (pow_add _ _ _).symm

/-- From below: for `2^(a+b) < q^a` and `2^(t+b) < q^t`, `C(a+b, a)^m ≤ S_q(t + (a+b) m)`. -/
theorem choose_pow_le_noDropCountQ {q t a b : ℕ} (ht : 2 ^ (t + b) < q ^ t)
    (hab : 2 ^ (a + b) < q ^ a) (m : ℕ) :
    (a + b).choose a ^ m ≤ noDropCountQ q (t + (a + b) * m) := by
  have hq : 1 ≤ q := by
    by_contra hc
    have h0 : q = 0 := by omega
    subst h0
    have h0 : (0 : ℕ) ^ t ≤ 1 := by rcases t with _ | t <;> simp
    have : 1 ≤ 2 ^ (t + b) := Nat.one_le_two_pow
    omega
  rw [← card_runBlockSet t a b m]
  exact card_le_noDropCountQ fun l hl =>
    ⟨length_of_mem_runBlockSet hl, (noDropLQ_of_mem_runBlockSet hq ht hab hl).1⟩

/-- The same with the entropy step in integers. -/
theorem pow_le_mul_noDropCountQ {q t a b : ℕ} (hb : 1 ≤ b) (ht : 2 ^ (t + b) < q ^ t)
    (hab : 2 ^ (a + b) < q ^ a) (m : ℕ) :
    (a + b) ^ ((a + b) * m) ≤
      ((a + b + 1) * a ^ a * b ^ b) ^ m * noDropCountQ q (t + (a + b) * m) := by
  have h1 := pow_le_succ_mul_choose a hb
  have h2 := choose_pow_le_noDropCountQ ht hab m
  calc (a + b) ^ ((a + b) * m) = ((a + b) ^ (a + b)) ^ m := by rw [pow_mul]
    _ ≤ ((a + b + 1) * ((a + b).choose a * a ^ a * b ^ b)) ^ m := Nat.pow_le_pow_left h1 m
    _ = ((a + b + 1) * a ^ a * b ^ b) ^ m * (a + b).choose a ^ m := by
        rw [← mul_pow]; congr 1; ring
    _ ≤ _ := Nat.mul_le_mul_left _ h2

end AcceleratedCollatz
