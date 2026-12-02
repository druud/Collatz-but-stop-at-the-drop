-- SPDX-License-Identifier: MIT
import AcceleratedCollatz.TRunDrop
import AcceleratedCollatz.TRhoMax
import AcceleratedCollatz.TMod4

/-!
  Runs against the rational cycle (C261, C262). A word s of length L and Order n with
  d = 2^L - 3^n > 0 has the cycle point x* = rho s / d (`cyclePt`); a start c drops at the end
  of s exactly when d c > rho s, that is c > x*. A run of a ones after a prefix p (Order o,
  length P) forces T^P(c) ≥ 2^a - 1, that is (3^o c + rho p)/2^P ≥ 2^a - 1.
  * `runDecides_iff`: that bound forces the drop of every rational c exactly when
    2^a - 1 > (3^o x* + rho p)/2^P, the point of the rational cycle where the run starts.
  * `cyclePt_le_runPt`: in an admissible word every such point is at least x* itself
    (2^P ≤ 3^o on a prefix that has not dropped).
  * `firstWord_run_le_two`: the wall word (the first word of Order n, rho = rho_max(n)) has no
    run longer than 2, as p2(m) + 2 < p2(m + 2) (8 < 9).
  * `firstWord_undecided`: with W(n) = ⌊rho_max(n)/d⌋ ≥ 3 no run of the wall word decides.
  * `firstRun_decides`: with W(n) < 3 and n ≥ 2 the first run, 11, decides every drop word of
    Order n.
  * `exists_undecided_iff`: for n ≥ 2, some drop word of Order n has no deciding run iff
    W(n) ≥ 3.
-/

namespace AcceleratedCollatz

/-- The cycle point x* = rho s / (2^L - 3^n) of a word. -/
def cyclePt (s : List Bool) : ℚ := rho s / (2 ^ s.length - 3 ^ order s)

/-- The point of the rational cycle after the prefix p: (3^o x* + rho p) / 2^P. -/
def runPt (s p : List Bool) : ℚ := (3 ^ order p * cyclePt s + rho p) / 2 ^ p.length

/-- The run bound T^P(c) ≥ 2^a - 1 after the prefix p forces the drop of every rational c. -/
def RunDecides (s p : List Bool) (a : ℕ) : Prop :=
  ∀ c : ℚ, (2 : ℚ) ^ a - 1 ≤ (3 ^ order p * c + rho p) / 2 ^ p.length →
    (rho s : ℚ) < (2 ^ s.length - 3 ^ order s) * c

/-- No run of s decides. -/
def RunUndecided (s : List Bool) : Prop :=
  ∀ p r a, s = p ++ List.replicate a true ++ r → 1 ≤ a → ¬ RunDecides s p a

/-- A run decides exactly when 2^a - 1 lies above the cycle point where it starts. -/
theorem runDecides_iff (s p : List Bool) (a : ℕ) (h : 3 ^ order s < 2 ^ s.length) :
    RunDecides s p a ↔ runPt s p < 2 ^ a - 1 := by
  have hD : (0 : ℚ) < 2 ^ s.length - 3 ^ order s := by
    have : ((3 ^ order s : ℕ) : ℚ) < ((2 ^ s.length : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at this
    linarith
  have hT : (0 : ℚ) < 3 ^ order p := by positivity
  have hQ : (0 : ℚ) < 2 ^ p.length := by positivity
  have hx : (2 ^ s.length - 3 ^ order s) * cyclePt s = rho s := by
    rw [cyclePt]; field_simp
  unfold RunDecides runPt
  generalize cyclePt s = x at hx ⊢
  generalize (2 : ℚ) ^ s.length - 3 ^ order s = D at hD hx ⊢
  generalize (3 : ℚ) ^ order p = T at hT ⊢
  generalize (2 : ℚ) ^ p.length = Q at hQ ⊢
  generalize (2 : ℚ) ^ a - 1 = A
  generalize ((rho p : ℕ) : ℚ) = rp
  rw [← hx]
  constructor
  · intro H
    have hc := H ((Q * A - rp) / T) (by
      rw [le_div_iff₀ hQ]; field_simp; linarith)
    have hxc : x < (Q * A - rp) / T := lt_of_mul_lt_mul_left hc hD.le
    rw [lt_div_iff₀ hT] at hxc
    rw [div_lt_iff₀ hQ]
    linarith
  · intro H c hc
    rw [div_lt_iff₀ hQ] at H
    rw [le_div_iff₀ hQ] at hc
    have : T * x < T * c := by linarith
    have hxc : x < c := lt_of_mul_lt_mul_left this hT.le
    exact mul_lt_mul_of_pos_left hxc hD

/-- On a prefix of an admissible word that has not reached the end, 2^P ≤ 3^o. -/
theorem pow_le_of_prefix {s p q : List Bool} (hA : Admissible s) (hs : s = p ++ q)
    (hq : q ≠ []) : 2 ^ p.length ≤ 3 ^ order p := by
  rcases Nat.eq_zero_or_pos p.length with h0 | hpos
  · rw [h0]; exact Nat.one_le_pow _ _ (by norm_num)
  · have hlt : p.length < s.length := by
      rw [hs, List.length_append]
      have : q.length ≠ 0 := by simpa using hq
      omega
    have h := ((admissible_iff_pow s).mp hA).1 p.length hlt hpos
    rw [hs, List.take_left' rfl] at h
    exact h.le

/-- In an admissible word every point of the rational cycle where a run starts is at least
    the cycle point x*. -/
theorem cyclePt_le_runPt {s p q : List Bool} (hA : Admissible s) (hs : s = p ++ q)
    (hq : q ≠ []) (hx : 0 ≤ cyclePt s) : cyclePt s ≤ runPt s p := by
  have hle : ((2 ^ p.length : ℕ) : ℚ) ≤ ((3 ^ order p : ℕ) : ℚ) := by
    exact_mod_cast pow_le_of_prefix hA hs hq
  push_cast at hle
  have hQ : (0 : ℚ) < 2 ^ p.length := by positivity
  have hr : (0 : ℚ) ≤ rho p := by positivity
  rw [runPt, le_div_iff₀ hQ]
  nlinarith

/-- p2(m) + 2 < p2(m + 2): 2^(p2(m) + 2) ≤ 8 3^m < 3^(m + 2). -/
theorem p2_of_add_two (m : ℕ) : p2_of m + 2 < p2_of (m + 2) := by
  have h1 := p2_of_spec_lower m
  have h2 := p2_of_spec (m + 2)
  have hp : 1 ≤ p2_of m := by
    rcases Nat.eq_zero_or_pos (p2_of m) with h | h
    · have := p2_of_spec m; rw [h] at this; simp at this
    · exact h
  by_contra hc
  have h3 : 2 ^ p2_of (m + 2) ≤ 2 ^ (p2_of m - 1 + 3) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_add] at h3
  have h4 : 3 ^ (m + 2) = 9 * 3 ^ m := by ring
  omega

/-- The letters of the wall word: true exactly at the places p2(m) - 1, m < n. -/
theorem firstWord_getElem? (n k : ℕ) :
    (firstWord n)[k]? = if k < p2_of n then some (decide (∃ m < n, k + 1 = p2_of m))
      else none := by
  have hw := eq_latestWord_of_rho_eq (firstWord_admissible n)
    (by rw [rho_firstWord, order_firstWord])
  rw [order_firstWord] at hw
  rw [hw, latestWord, List.getElem?_map]
  by_cases hk : k < p2_of n <;> simp [hk]

theorem p2_of_mono' {i j : ℕ} (h : i ≤ j) : p2_of i ≤ p2_of j := by
  unfold p2_of
  have := Nat.log_mono_right (b := 2) (Nat.pow_le_pow_right (by norm_num : 0 < 3) h)
  omega

/-- The wall word has no run longer than 2. -/
theorem firstWord_run_le_two {n a : ℕ} {p r : List Bool}
    (h : firstWord n = p ++ List.replicate a true ++ r) : a ≤ 2 := by
  by_contra ha
  have key : ∀ i < a, ∃ m < n, p.length + i + 1 = p2_of m := by
    intro i hi
    have h1 : (firstWord n)[p.length + i]? = some true := by
      rw [h, List.append_assoc, List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left (by simp; omega)]
      simp [hi]
    rw [firstWord_getElem?] at h1
    split_ifs at h1 with hk
    simpa using h1
  obtain ⟨m0, -, h0⟩ := key 0 (by omega)
  obtain ⟨m1, -, h1⟩ := key 1 (by omega)
  obtain ⟨m2, -, h2⟩ := key 2 (by omega)
  have a01 : m0 < m1 := by
    by_contra hc; have := p2_of_mono' (Nat.le_of_not_lt hc); omega
  have a12 : m1 < m2 := by
    by_contra hc; have := p2_of_mono' (Nat.le_of_not_lt hc); omega
  have := p2_of_mono' (show m0 + 2 ≤ m2 by omega)
  have := p2_of_add_two m0
  omega

/-- The cycle point of the wall word: rho_max(n) / (2^p2(n) - 3^n). -/
theorem cyclePt_firstWord (n : ℕ) :
    cyclePt (firstWord n) = rhoMax n / (2 ^ p2_of n - 3 ^ n) := by
  rw [cyclePt, rho_firstWord, length_firstWord, order_firstWord]

theorem three_pow_lt_two_pow_p2_q (n : ℕ) : (3 : ℚ) ^ n < 2 ^ p2_of n := by
  exact_mod_cast p2_of_spec n

/-- With W(n) ≥ 3, that is 3 (2^p2(n) - 3^n) ≤ rho_max(n), no run of the wall word decides. -/
theorem firstWord_undecided {n : ℕ} (hW : 3 * (2 ^ p2_of n - 3 ^ n) ≤ rhoMax n) :
    RunUndecided (firstWord n) := by
  intro p r a hs ha hdec
  have hA := firstWord_admissible n
  have h3 : 3 ^ order (firstWord n) < 2 ^ (firstWord n).length :=
    (seqProduct_lt_one_iff _).1 hA.lt_one
  rw [runDecides_iff _ _ _ h3] at hdec
  have ha2 := firstWord_run_le_two hs
  have hD := three_pow_lt_two_pow_p2_q n
  have hWq : (3 : ℚ) * (2 ^ p2_of n - 3 ^ n) ≤ rhoMax n := by
    have : ((3 * (2 ^ p2_of n - 3 ^ n) : ℕ) : ℚ) ≤ (rhoMax n : ℚ) := by exact_mod_cast hW
    rw [Nat.cast_mul, Nat.cast_sub (p2_of_spec n).le] at this
    push_cast at this
    exact this
  have hx3 : 3 ≤ cyclePt (firstWord n) := by
    rw [cyclePt_firstWord, le_div_iff₀ (by linarith)]
    exact hWq
  have hle := cyclePt_le_runPt hA (by rw [hs, List.append_assoc])
    (q := List.replicate a true ++ r) (by simp; omega) (by linarith)
  have hA2 : (2 : ℚ) ^ a ≤ 4 := by
    calc (2 : ℚ) ^ a ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) ha2
      _ = 4 := by norm_num
  linarith

/-- With W(n) < 3 and n ≥ 2 the first run, 11, decides every drop word of Order n. -/
theorem firstRun_decides {n : ℕ} {s : List Bool} (hn : 2 ≤ n) (hA : Admissible s)
    (ho : order s = n) (hW : rhoMax n < 3 * (2 ^ p2_of n - 3 ^ n)) :
    s = [] ++ List.replicate 2 true ++ s.drop 2 ∧ RunDecides s [] 2 := by
  have ht := admissible_take_two s hA (by omega)
  refine ⟨?_, ?_⟩
  · have := List.take_append_drop 2 s
    rw [ht] at this
    simpa using this.symm
  have h3 : 3 ^ order s < 2 ^ s.length := (seqProduct_lt_one_iff _).1 hA.lt_one
  rw [runDecides_iff _ _ _ h3]
  have hL : s.length = p2_of n := by rw [← ho]; exact admissible_length _ hA
  have hD := three_pow_lt_two_pow_p2_q n
  have hWq : (rhoMax n : ℚ) < 3 * (2 ^ p2_of n - 3 ^ n) := by
    have : ((rhoMax n : ℕ) : ℚ) < ((3 * (2 ^ p2_of n - 3 ^ n) : ℕ) : ℚ) := by
      exact_mod_cast hW
    rw [Nat.cast_mul, Nat.cast_sub (p2_of_spec n).le] at this
    push_cast at this
    exact this
  have hr : (rho s : ℚ) ≤ rhoMax n := by
    have := rho_le_rhoMax hA
    rw [ho] at this
    exact_mod_cast this
  have h0 : rho [] = 0 := rfl
  have h0' : order [] = 0 := rfl
  rw [runPt, cyclePt, hL, ho, h0, h0', List.length_nil, pow_zero, one_mul, Nat.cast_zero,
    add_zero, pow_zero, div_one, div_lt_iff₀ (by linarith)]
  norm_num
  linarith

/-- For n ≥ 2: some drop word of Order n has no deciding run iff W(n) ≥ 3. -/
theorem exists_undecided_iff {n : ℕ} (hn : 2 ≤ n) :
    (∃ s, Admissible s ∧ order s = n ∧ RunUndecided s) ↔
      3 * (2 ^ p2_of n - 3 ^ n) ≤ rhoMax n := by
  constructor
  · rintro ⟨s, hA, ho, hU⟩
    by_contra hW
    obtain ⟨hs, hdec⟩ := firstRun_decides hn hA ho (Nat.lt_of_not_le hW)
    exact hU [] (s.drop 2) 2 hs (by norm_num) hdec
  · intro hW
    exact ⟨firstWord n, firstWord_admissible n, order_firstWord n, firstWord_undecided hW⟩

end AcceleratedCollatz
