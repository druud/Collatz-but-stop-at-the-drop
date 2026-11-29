-- SPDX-License-Identifier: MIT
import AcceleratedCollatz.Zeta.TParityIsometry
import Mathlib.NumberTheory.Padics.RingHoms

/-!
  The parity map on all of Z_2 (C204; zeta paper, proof of Theorem thm:nodrop).

  Read the first k parity letters of x as a number below 2^k, `parVal x k` (letter i has
  weight 2^i). By `TParityIsometry` it depends only on x mod 2^k, and it is a bijection on the
  residues below 2^k. For z ∈ Z_2 the values at the approximations `z.appr k` are compatible, so
  they define `parityZ2 z ∈ Z_2` (`PadicInt.ofIntSeq`). Then, level by level,

    parityZ2 z ≡ parityZ2 w (mod 2^k)  ↔  z ≡ w (mod 2^k)      (`toZModPow_parityZ2_eq_iff`),

  so the parity map keeps the 2-adic distance; it is a bijection of Z_2 (`parityZ2_bijective`,
  onto without compactness: the inverse is built the same way), and on x ∈ ℕ its residues
  mod 2^k are the first k letters of x (`toZModPow_parityZ2_natCast`).
  All in residues; no real numbers enter.
-/

namespace AcceleratedCollatz

open PadicInt

/-- The binary value of a word, letter i of weight 2^i. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * bitsVal l

theorem bitsVal_lt (l : List Bool) : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsVal]
  | cons b l ih =>
    simp only [bitsVal, List.length_cons, pow_succ]
    have : b.toNat ≤ 1 := Bool.toNat_le b
    omega

theorem bitsVal_append (l₁ l₂ : List Bool) :
    bitsVal (l₁ ++ l₂) = bitsVal l₁ + 2 ^ l₁.length * bitsVal l₂ := by
  induction l₁ with
  | nil => simp [bitsVal]
  | cons b l ih => simp only [List.cons_append, bitsVal, ih, List.length_cons, pow_succ]; ring

theorem bitsVal_inj {l₁ l₂ : List Bool} (hl : l₁.length = l₂.length)
    (h : bitsVal l₁ = bitsVal l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons b l ih =>
    cases l₂ with
    | nil => simp at hl
    | cons c m =>
      simp only [bitsVal] at h
      have hb : b.toNat ≤ 1 := Bool.toNat_le b
      have hc : c.toNat ≤ 1 := Bool.toNat_le c
      have e1 : b.toNat = c.toNat := by omega
      have e2 : bitsVal l = bitsVal m := by omega
      have : b = c := by cases b <;> cases c <;> simp_all
      rw [this, ih (by simpa using hl) e2]

/-- The first k parity letters of x as a number below 2^k. -/
def parVal (x k : ℕ) : ℕ := bitsVal (tBits x k)

theorem parVal_lt (x k : ℕ) : parVal x k < 2 ^ k := by
  have := bitsVal_lt (tBits x k); rwa [length_tBits] at this

theorem parVal_eq_iff (x y k : ℕ) : parVal x k = parVal y k ↔ x ≡ y [MOD 2 ^ k] := by
  rw [← tBits_eq_iff_modEq]
  exact ⟨fun h => bitsVal_inj (by simp [length_tBits]) h, fun h => by unfold parVal; rw [h]⟩

theorem parVal_mod (x j k : ℕ) (hjk : j ≤ k) : parVal x k % 2 ^ j = parVal x j := by
  unfold parVal
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [tBits_add, bitsVal_append, length_tBits, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by have := bitsVal_lt (tBits x j); rwa [length_tBits] at this)]

/-- The parity values of a compatible sequence of residues are compatible. -/
theorem parVal_compat {f : ℕ → ℕ} (hf : ∀ i, f (i + 1) ≡ f i [MOD 2 ^ i]) (i : ℕ) :
    (2 : ℤ) ^ i ∣ (parVal (f (i + 1)) (i + 1) : ℤ) - parVal (f i) i := by
  have h1 : parVal (f (i + 1)) (i + 1) % 2 ^ i = parVal (f i) i := by
    rw [parVal_mod _ _ _ (by omega)]
    exact (parVal_eq_iff _ _ _).2 (hf i)
  have h2 : parVal (f i) i ≡ parVal (f (i + 1)) (i + 1) [MOD 2 ^ i] := by
    rw [Nat.ModEq, h1, Nat.mod_eq_of_lt (parVal_lt _ _)]
  have := Nat.modEq_iff_dvd.1 h2
  exact_mod_cast this

theorem appr_compat (z : ℤ_[2]) (i : ℕ) : z.appr (i + 1) ≡ z.appr i [MOD 2 ^ i] := by
  have h := dvd_appr_sub_appr z i (i + 1) (by omega)
  have hm := appr_mono z (show i ≤ i + 1 by omega)
  exact (Nat.modEq_iff_dvd' hm).2 h |>.symm

theorem parityZ2_hi (z : ℤ_[2]) (i : ℕ) :
    ((2 : ℕ) : ℤ) ^ i ∣ (fun n => (parVal (z.appr n) n : ℤ)) (i + 1) -
      (fun n => (parVal (z.appr n) n : ℤ)) i := by
  have := parVal_compat (appr_compat z) i
  simp only [Nat.cast_ofNat]; exact this

/-- The parity map on Z_2. -/
noncomputable def parityZ2 (z : ℤ_[2]) : ℤ_[2] :=
  PadicInt.ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub (fun n => (parVal (z.appr n) n : ℤ)) 2
    (parityZ2_hi z))

theorem toZModPow_parityZ2 (z : ℤ_[2]) (k : ℕ) :
    toZModPow k (parityZ2 z) = (parVal (z.appr k) k : ZMod (2 ^ k)) := by
  have := toZModPow_ofIntSeq_of_pow_dvd_sub (fun n => (parVal (z.appr n) n : ℤ)) 2
    (parityZ2_hi z) k
  unfold parityZ2
  rw [this]; push_cast; rfl

theorem toZModPow_eq_appr (z : ℤ_[2]) (k : ℕ) : toZModPow k z = (z.appr k : ZMod (2 ^ k)) := rfl

theorem natCast_eq_iff_of_lt {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (a : ZMod (2 ^ k)) = b ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff']
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- The parity map keeps the 2-adic distance: level by level. -/
theorem toZModPow_parityZ2_eq_iff (z w : ℤ_[2]) (k : ℕ) :
    toZModPow k (parityZ2 z) = toZModPow k (parityZ2 w) ↔ toZModPow k z = toZModPow k w := by
  rw [toZModPow_parityZ2, toZModPow_parityZ2, toZModPow_eq_appr, toZModPow_eq_appr,
    natCast_eq_iff_of_lt (parVal_lt _ _) (parVal_lt _ _),
    natCast_eq_iff_of_lt (appr_lt _ _) (appr_lt _ _), parVal_eq_iff]
  exact ⟨fun h => Nat.ModEq.eq_of_lt_of_lt h (appr_lt _ _) (appr_lt _ _), fun h => by rw [h]⟩

theorem parityZ2_injective : Function.Injective parityZ2 := by
  intro z w h
  exact ext_of_toZModPow.mp fun k => (toZModPow_parityZ2_eq_iff z w k).1 (by rw [h])

/-- For every residue r below 2^k, the start below 2^k whose parity value is r. -/
theorem exists_parVal_eq (k r : ℕ) (hr : r < 2 ^ k) : ∃ x, x < 2 ^ k ∧ parVal x k = r := by
  -- the map x ↦ parVal x k is injective on [0, 2^k) into [0, 2^k), hence onto
  have hinj : Set.InjOn (fun x => parVal x k) (Set.Iio (2 ^ k)) := by
    intro x hx y hy h
    exact Nat.ModEq.eq_of_lt_of_lt ((parVal_eq_iff x y k).1 h) hx hy
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range (2 ^ k))
    (t := Finset.range (2 ^ k)) (fun x _ => parVal x k) (fun x _ => by simp [parVal_lt])
    (fun x y hx hy h => hinj (by simpa using hx) (by simpa using hy) h) le_rfl
  obtain ⟨x, hx, he⟩ := hsurj r (by simpa using hr)
  exact ⟨x, by simpa using hx, he.symm⟩

theorem parityZ2_surjective : Function.Surjective parityZ2 := by
  intro w
  choose g hg he using fun k => exists_parVal_eq k (w.appr k) (appr_lt w k)
  have hc : ∀ i, g (i + 1) ≡ g i [MOD 2 ^ i] := by
    intro i
    rw [← parVal_eq_iff, ← parVal_mod _ _ _ (show i ≤ i + 1 by omega), he, he]
    have h := dvd_appr_sub_appr w i (i + 1) (by omega)
    have hm := appr_mono w (show i ≤ i + 1 by omega)
    have := (Nat.modEq_iff_dvd' hm).2 h
    rw [Nat.ModEq] at this
    rw [← this, Nat.mod_eq_of_lt (appr_lt w i)]
  have hd : ∀ i, ((2 : ℕ) : ℤ) ^ i ∣ (fun n => (g n : ℤ)) (i + 1) - (fun n => (g n : ℤ)) i := by
    intro i
    have := (Nat.modEq_iff_dvd.1 (hc i).symm)
    simp only [Nat.cast_ofNat]; push_cast at this; exact this
  let z := PadicInt.ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub (fun n => (g n : ℤ)) 2 hd)
  have hz : ∀ k, toZModPow k z = (g k : ZMod (2 ^ k)) := fun k => by
    have := toZModPow_ofIntSeq_of_pow_dvd_sub (fun n => (g n : ℤ)) 2 hd k
    push_cast at this; exact this
  refine ⟨z, ext_of_toZModPow.mp fun k => ?_⟩
  rw [toZModPow_parityZ2, toZModPow_eq_appr w]
  have ha : z.appr k = g k := by
    have := hz k
    rw [toZModPow_eq_appr, natCast_eq_iff_of_lt (appr_lt _ _) (hg k)] at this
    exact this
  rw [ha, he]

theorem parityZ2_bijective : Function.Bijective parityZ2 :=
  ⟨parityZ2_injective, parityZ2_surjective⟩

/-- On the starts x ∈ ℕ, the residues of the parity map are the first letters of x. -/
theorem toZModPow_parityZ2_natCast (x k : ℕ) :
    toZModPow k (parityZ2 (x : ℤ_[2])) = (parVal x k : ZMod (2 ^ k)) := by
  rw [toZModPow_parityZ2]
  congr 1
  apply (parVal_eq_iff _ _ _).2
  have h := toZModPow_eq_appr (x : ℤ_[2]) k
  rw [map_natCast] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 h.symm

end AcceleratedCollatz
