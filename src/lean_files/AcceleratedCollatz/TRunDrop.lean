-- SPDX-License-Identifier: MIT
import AcceleratedCollatz.TFiniteCheckNext
import AcceleratedCollatz.TRhinBound
import AcceleratedCollatz.TMersenne
import AcceleratedCollatz.TCongruenceSplit
import AcceleratedCollatz.TRhoLower
import AcceleratedCollatz.TCorrespondence

/-!
  Words with at most 24 one-runs drop, given `RhinBound 1 14` (C230, C231). A run word
  1^a₁ 0^b₁ ... 1^a_k 0^b_k (`runWord`, every a_j ≥ 1) has, with P_j the length and o_j the
  Order before run j and x_j = T^(P_j)(c) for its class id c:
  * rho s ≤ k 3^n for admissible s (`rho_runWord_le`): run j adds 3^(n - o_j) 2^(P_j)
    at most, and 2^(P_j) ≤ 3^(o_j) on an admissible prefix;
  * x_j ≥ 2^(a_j) - 1, as its bits start with a_j ones; so with
    2^(P_j) x_j = 3^(o_j) c + rho(prefix), the word drops once
    K 2^L 3^(o_j) < d 2^(P_j) (2^(a_j) - 1) (`drop_of_run_split`);
  * with Rhin's bound, that holds once 96 L^14 3^(o_j) < 2^(P_j + a_j). If it fails for every
    j, then with 96 L^14 < 2^β and 3^5 < 2^8: 5 (P_j + a_j) < 5β + 8 o_j, hence
    5 (3 o_(j+1) + 5β) ≤ 8 (3 o_j + 5β) and 5^k (3n + 5β) ≤ 8^k 5β. For k ≤ 24 and
    n ≥ 64497107 that is false (`runWord_drop`).
  Below Order 64497107, `classDropsAt_le_64497106` (with its range check hX) covers every
  word (`runWord_drop_all`).
-/

namespace AcceleratedCollatz

/-- One run: a ones, then b zeros. -/
def runBlock (r : ℕ × ℕ) : List Bool := List.replicate r.1 true ++ List.replicate r.2 false

/-- The word of a list of runs. -/
def runWord (rs : List (ℕ × ℕ)) : List Bool := rs.flatMap runBlock

theorem runWord_nil : runWord [] = [] := rfl

theorem runWord_append (rs ts : List (ℕ × ℕ)) :
    runWord (rs ++ ts) = runWord rs ++ runWord ts := by
  simp [runWord]

theorem runWord_singleton (r : ℕ × ℕ) : runWord [r] = runBlock r := by
  simp [runWord]

theorem runWord_cons (r : ℕ × ℕ) (rs : List (ℕ × ℕ)) :
    runWord (r :: rs) = runBlock r ++ runWord rs := by
  simp [runWord]

theorem order_runBlock (r : ℕ × ℕ) : order (runBlock r) = r.1 := by
  simp [runBlock, order]

theorem length_runBlock (r : ℕ × ℕ) : (runBlock r).length = r.1 + r.2 := by
  simp [runBlock]

theorem rho_runBlock (r : ℕ × ℕ) : rho (runBlock r) + 2 ^ r.1 = 3 ^ r.1 := by
  rw [runBlock, rho_append_replicate_false]
  exact rho_replicate_true _

theorem runWord_take_succ (rs : List (ℕ × ℕ)) (j : ℕ) (hj : j < rs.length) :
    runWord (rs.take (j + 1)) = runWord (rs.take j) ++ runBlock rs[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, runWord_append,
    runWord_singleton]

/-- The word split at run j. -/
theorem runWord_split (rs : List (ℕ × ℕ)) (j : ℕ) (hj : j < rs.length) :
    runWord rs = runWord (rs.take j) ++ List.replicate rs[j].1 true ++
      (List.replicate rs[j].2 false ++ runWord (rs.drop (j + 1))) := by
  conv_lhs => rw [← List.take_append_drop j rs, List.drop_eq_getElem_cons hj]
  rw [runWord_append, runWord_cons, runBlock]
  simp only [List.append_assoc]

/-- rho of a run word: at most one 3^Order per run, when every run starts at a prefix
  with 2^length ≤ 3^Order. -/
theorem rho_runWord_le (rs : List (ℕ × ℕ))
    (h : ∀ j < rs.length,
      2 ^ (runWord (rs.take j)).length ≤ 3 ^ order (runWord (rs.take j))) :
    rho (runWord rs) ≤ rs.length * 3 ^ order (runWord rs) := by
  induction rs using List.reverseRecOn with
  | nil => simp [runWord_nil, rho, affineNum]
  | append_singleton rs r ih =>
    have ih' := ih (fun j hj => by
      have := h j (by simp; omega)
      rwa [List.take_append_of_le_length hj.le] at this)
    have hlast := h rs.length (by simp)
    rw [List.take_append_of_le_length le_rfl, List.take_length] at hlast
    rw [runWord_append, runWord_singleton, rho_append, order_append, order_runBlock,
      List.length_append, List.length_singleton, pow_add]
    have hb := rho_runBlock r
    have h1 : 2 ^ (runWord rs).length * rho (runBlock r) ≤
        3 ^ order (runWord rs) * 3 ^ r.1 :=
      Nat.mul_le_mul hlast (Nat.le.intro hb)
    have h2 := Nat.mul_le_mul_left (3 ^ r.1) ih'
    nlinarith [h1, h2]

/-- The drop at run a of p ++ 1^a ++ r: its T-value after p is at least 2^a - 1. -/
theorem drop_of_run_split (p r : List Bool) (a K : ℕ) (ha : 1 ≤ a)
    (h3 : 3 ^ order (p ++ List.replicate a true ++ r) <
      2 ^ (p ++ List.replicate a true ++ r).length)
    (hs : rho (p ++ List.replicate a true ++ r) ≤ K * 3 ^ order (p ++ List.replicate a true ++ r))
    (hp : rho p ≤ K * 3 ^ order p)
    (hd : K * 2 ^ (p ++ List.replicate a true ++ r).length * 3 ^ order p <
      d_23 (p ++ List.replicate a true ++ r) * (2 ^ p.length * (2 ^ a - 1))) :
    rho (p ++ List.replicate a true ++ r) <
      d_23 (p ++ List.replicate a true ++ r) * classId (p ++ List.replicate a true ++ r) := by
  have hbits := tBits_classId (p ++ List.replicate a true ++ r)
  generalize hs' : p ++ List.replicate a true ++ r = s at *
  generalize hc : classId s = c at *
  have hlen : s.length = p.length + (a + r.length) := by
    rw [← hs']; simp only [List.length_append, List.length_replicate]; omega
  have hsplit := tBits_add c p.length (a + r.length)
  rw [← hlen, hbits] at hsplit
  have hp' : tBits c p.length = p := by
    have := tBits_take c s.length p.length (by omega)
    rw [hbits, ← hs', List.append_assoc, List.take_left' rfl] at this
    exact this.symm
  rw [hp', ← hs', List.append_assoc] at hsplit
  have hx : tBits (tStep^[p.length] c) (a + r.length) = List.replicate a true ++ r :=
    (List.append_cancel_left hsplit).symm
  have hxa : tBits (tStep^[p.length] c) a = List.replicate a true := by
    have := tBits_take (tStep^[p.length] c) (a + r.length) a (by omega)
    rw [hx, List.take_left' (by simp)] at this
    exact this.symm
  have hmod := modEq_of_tBits_eq _ (2 ^ a - 1) a (by rw [hxa, tBits_mersenne])
  have hxge : 2 ^ a - 1 ≤ tStep^[p.length] c := by
    have h1 : (2 ^ a - 1) % 2 ^ a = 2 ^ a - 1 :=
      Nat.mod_eq_of_lt (Nat.sub_lt (by positivity) (by norm_num))
    have h2 := Nat.mod_le (tStep^[p.length] c) (2 ^ a)
    rw [hmod, h1] at h2
    exact h2
  have hform := tStep_iterate_nForm p.length c
  rw [hp'] at hform
  generalize tStep^[p.length] c = x at hxge hform
  generalize hA1 : 2 ^ a - 1 = A1 at hd hxge
  generalize hD : d_23 s = D at hd ⊢
  have hDdef : D + 3 ^ order s = 2 ^ s.length := by
    rw [← hD, d_23]; omega
  rw [← hDdef] at hd
  generalize 3 ^ order p = T at hd hp hform
  generalize 3 ^ order s = E at hd hs hDdef
  generalize 2 ^ p.length = Q at hd hform
  have e1 : D * (Q * A1) ≤ D * (Q * x) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hxge)
  have e3 : D * rho p ≤ D * (K * T) := Nat.mul_le_mul_left _ hp
  have e5 : T * rho s ≤ T * (K * E) := Nat.mul_le_mul_left _ hs
  have key : T * rho s < T * (D * c) := by nlinarith [e1, e3, e5, hform, hd]
  exact Nat.lt_of_mul_lt_mul_left key

/-- 8^24 5 (14 ℓ + 35) < 5^24 3 2^ℓ from ℓ = 26 on. -/
theorem runDrop_arith (ℓ : ℕ) (hℓ : 26 ≤ ℓ) :
    8 ^ 24 * 5 * (14 * ℓ + 35) < 5 ^ 24 * 3 * 2 ^ ℓ := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    have h70 : 70 ≤ 5 * (14 * m + 35) := by omega
    calc 8 ^ 24 * 5 * (14 * (m + 1) + 35) = 8 ^ 24 * 5 * (14 * m + 35) + 8 ^ 24 * 70 := by ring
      _ ≤ 2 * (8 ^ 24 * 5 * (14 * m + 35)) := by nlinarith
      _ < 2 * (5 ^ 24 * 3 * 2 ^ m) := by linarith
      _ = 5 ^ 24 * 3 * 2 ^ (m + 1) := by ring

/-- Run words with at most 24 one-runs drop from Order 64497107 on, given Rhin's bound. -/
theorem runWord_drop (hR : RhinBound 1 14) (rs : List (ℕ × ℕ)) (hpos : ∀ r ∈ rs, 1 ≤ r.1)
    (hk : rs.length ≤ 24) (hA : Admissible (runWord rs))
    (hn : 64497107 ≤ order (runWord rs)) :
    rho (runWord rs) < d_23 (runWord rs) * classId (runWord rs) := by
  have hL : (runWord rs).length = p2_of (order (runWord rs)) := admissible_length _ hA
  have h3 : 3 ^ order (runWord rs) < 2 ^ (runWord rs).length :=
    (seqProduct_lt_one_iff _).1 hA.lt_one
  have hRn := hR (order (runWord rs)) (by omega)
  rw [← hL, one_mul] at hRn
  -- every run starts at a prefix with 2^length ≤ 3^Order
  have hpre : ∀ j < rs.length,
      2 ^ (runWord (rs.take j)).length ≤ 3 ^ order (runWord (rs.take j)) := by
    intro j hj
    rcases Nat.eq_zero_or_pos (runWord (rs.take j)).length with h0 | hpos'
    · rw [h0, pow_zero]; exact Nat.one_le_pow _ _ (by norm_num)
    · have hsp := runWord_split rs j hj
      have haj := hpos _ (List.getElem_mem hj)
      have hlt : (runWord (rs.take j)).length < (runWord rs).length := by
        rw [hsp]; simp; omega
      have h := hA.prefix_gt _ hpos' hlt
      rw [hsp, List.append_assoc, List.take_left' rfl, one_lt_seqProduct_iff] at h
      exact h.le
  have hrho : rho (runWord rs) ≤ rs.length * 3 ^ order (runWord rs) := rho_runWord_le rs hpre
  by_contra hnd
  -- every run fails the drop test
  have hall : ∀ j (hj : j < rs.length),
      2 ^ ((runWord (rs.take j)).length + rs[j].1) ≤
        96 * (runWord rs).length ^ 14 * 3 ^ order (runWord (rs.take j)) := by
    intro j hj
    by_contra hgt
    push Not at hgt
    apply hnd
    have hsp := runWord_split rs j hj
    have haj := hpos _ (List.getElem_mem hj)
    have hpj : rho (runWord (rs.take j)) ≤ rs.length * 3 ^ order (runWord (rs.take j)) := by
      have := rho_runWord_le (rs.take j) (fun i hi => by
        have hi' : i < j := by simp at hi; omega
        rw [List.take_take, min_eq_left hi'.le]
        exact hpre i (by omega))
      have hlen : (rs.take j).length ≤ rs.length := by simp
      exact this.trans (Nat.mul_le_mul_right _ hlen)
    have hd : rs.length * 2 ^ (runWord rs).length * 3 ^ order (runWord (rs.take j)) <
        d_23 (runWord rs) * (2 ^ (runWord (rs.take j)).length * (2 ^ rs[j].1 - 1)) := by
      have hL1 : 1 ≤ (runWord rs).length ^ 14 := Nat.one_le_pow _ _ (by
        have := order_le_length (runWord rs); omega)
      have hA2 : 2 ≤ 2 ^ rs[j].1 := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ rs[j].1 := Nat.pow_le_pow_right (by norm_num) haj
      rw [pow_add] at hgt
      obtain ⟨D, hDe⟩ : ∃ D, 2 ^ (runWord rs).length = D + 3 ^ order (runWord rs) :=
        ⟨_, (Nat.sub_add_cancel h3.le).symm⟩
      have hD := hRn
      rw [hDe, Nat.add_sub_cancel] at hD
      have hD1 : 1 ≤ D := by omega
      rw [d_23, hDe, Nat.add_sub_cancel]
      generalize 2 ^ rs[j].1 = A at hgt hA2 ⊢
      generalize 3 ^ order (runWord (rs.take j)) = T at hgt ⊢
      generalize 2 ^ (runWord (rs.take j)).length = Q at hgt ⊢
      generalize (runWord rs).length ^ 14 = M at hgt hD hL1
      generalize 3 ^ order (runWord rs) = E at hD ⊢
      obtain ⟨A1, rfl⟩ : ∃ A1, A = A1 + 1 := ⟨A - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have g1 : D * (96 * M * T) < D * (Q * (A1 + 1)) :=
        Nat.mul_lt_mul_of_pos_left hgt (by omega)
      have g2 : rs.length * (D + E) * T ≤ 24 * (D + M * D) * T :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hk (by omega))
      have g3 : D ≤ M * D := Nat.le_mul_of_pos_left D (by omega)
      have g4 : Q * (A1 + 1) ≤ 2 * (Q * A1) := by nlinarith
      nlinarith [g1, g2, g3, g4]
    have key := drop_of_run_split (runWord (rs.take j))
      (List.replicate rs[j].2 false ++ runWord (rs.drop (j + 1))) rs[j].1 rs.length haj
      (by rw [← hsp]; exact h3) (by rw [← hsp]; exact hrho) hpj (by rw [← hsp]; exact hd)
    rwa [← hsp] at key
  -- β = 14 ℓ + 35 with ℓ = log2 n: 96 L^14 < 2^β
  set n := order (runWord rs) with hndef
  set ℓ := Nat.log 2 n with hℓ
  have hnl : n < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hln : 2 ^ ℓ ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hLn : (runWord rs).length < 2 ^ (ℓ + 2) := by
    rw [hL, pow_succ]; have := p2_of_le_two_mul (n := n) (by omega); omega
  have hB : 96 * (runWord rs).length ^ 14 < 2 ^ (14 * ℓ + 35) := by
    have h14 : (runWord rs).length ^ 14 < (2 ^ (ℓ + 2)) ^ 14 :=
      Nat.pow_lt_pow_left hLn (by norm_num)
    rw [← pow_mul] at h14
    have : 2 ^ (14 * ℓ + 35) = 2 ^ 7 * 2 ^ ((ℓ + 2) * 14) := by
      rw [← pow_add]; congr 1; ring
    rw [this]
    calc 96 * (runWord rs).length ^ 14 < 96 * 2 ^ ((ℓ + 2) * 14) :=
          Nat.mul_lt_mul_of_pos_left h14 (by norm_num)
      _ ≤ 2 ^ 7 * 2 ^ ((ℓ + 2) * 14) := Nat.mul_le_mul_right _ (by norm_num)
  set β := 14 * ℓ + 35 with hβ
  -- exponent form: 5 (P_j + a_j) < 5β + 8 o_j
  have hexp : ∀ j (hj : j < rs.length),
      5 * ((runWord (rs.take j)).length + rs[j].1) <
        5 * β + 8 * order (runWord (rs.take j)) := by
    intro j hj
    have h1 := hall j hj
    have h2 : 2 ^ ((runWord (rs.take j)).length + rs[j].1) <
        2 ^ β * 3 ^ order (runWord (rs.take j)) :=
      lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right hB (by positivity))
    have h5 := Nat.pow_lt_pow_left h2 (by norm_num : (5 : ℕ) ≠ 0)
    have h35 : (3 ^ order (runWord (rs.take j))) ^ 5 ≤ 2 ^ (8 * order (runWord (rs.take j))) := by
      rw [← pow_mul, mul_comm, pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) _
    rw [mul_pow, ← pow_mul, ← pow_mul] at h5
    have h6 : 2 ^ (((runWord (rs.take j)).length + rs[j].1) * 5) <
        2 ^ (5 * β + 8 * order (runWord (rs.take j))) := by
      rw [pow_add]
      calc _ < _ := h5
        _ ≤ 2 ^ (β * 5) * 2 ^ (8 * order (runWord (rs.take j))) := Nat.mul_le_mul_left _ h35
        _ = _ := by rw [mul_comm β 5]
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h6
    omega
  -- the recursion 5^j (3 o_j + 5β) ≤ 8^j 5β
  have hrec : ∀ j ≤ rs.length,
      5 ^ j * (3 * order (runWord (rs.take j)) + 5 * β) ≤ 8 ^ j * (5 * β) := by
    intro j
    induction j with
    | zero => intro _; simp [runWord_nil, order]
    | succ j ih =>
      intro hj
      have hj' : j < rs.length := by omega
      have ihj := ih hj'.le
      have he := hexp j hj'
      have hol := order_le_length (runWord (rs.take j))
      rw [runWord_take_succ rs j hj', order_append, order_runBlock]
      have step : 5 * (3 * (order (runWord (rs.take j)) + rs[j].1) + 5 * β) ≤
          8 * (3 * order (runWord (rs.take j)) + 5 * β) := by omega
      calc 5 ^ (j + 1) * (3 * (order (runWord (rs.take j)) + rs[j].1) + 5 * β)
          = 5 ^ j * (5 * (3 * (order (runWord (rs.take j)) + rs[j].1) + 5 * β)) := by ring
        _ ≤ 5 ^ j * (8 * (3 * order (runWord (rs.take j)) + 5 * β)) :=
          Nat.mul_le_mul_left _ step
        _ = 8 * (5 ^ j * (3 * order (runWord (rs.take j)) + 5 * β)) := by ring
        _ ≤ 8 * (8 ^ j * (5 * β)) := Nat.mul_le_mul_left _ ihj
        _ = 8 ^ (j + 1) * (5 * β) := by ring
  have hk' := hrec rs.length le_rfl
  rw [List.take_length, ← hndef] at hk'
  obtain ⟨m, hm⟩ : ∃ m, 24 = rs.length + m := ⟨24 - rs.length, by omega⟩
  have h24 : 5 ^ 24 * (3 * n + 5 * β) ≤ 8 ^ 24 * (5 * β) := by
    rw [hm, pow_add, pow_add]
    calc 5 ^ rs.length * 5 ^ m * (3 * n + 5 * β)
        = 5 ^ m * (5 ^ rs.length * (3 * n + 5 * β)) := by ring
      _ ≤ 5 ^ m * (8 ^ rs.length * (5 * β)) := Nat.mul_le_mul_left _ hk'
      _ ≤ 8 ^ m * (8 ^ rs.length * (5 * β)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
      _ = 8 ^ rs.length * 8 ^ m * (5 * β) := by ring
  -- contradiction: 8^24 5 β < 5^24 3 n
  have hcon : 8 ^ 24 * 5 * β < 5 ^ 24 * 3 * n := by
    rcases Nat.lt_or_ge ℓ 26 with hl | hl
    · have hβ' : β ≤ 385 := by omega
      calc 8 ^ 24 * 5 * β ≤ 8 ^ 24 * 5 * 385 := Nat.mul_le_mul_left _ hβ'
        _ < 5 ^ 24 * 3 * 64497107 := by norm_num
        _ ≤ 5 ^ 24 * 3 * n := Nat.mul_le_mul_left _ hn
    · calc 8 ^ 24 * 5 * β < 5 ^ 24 * 3 * 2 ^ ℓ := runDrop_arith ℓ hl
        _ ≤ 5 ^ 24 * 3 * n := Nat.mul_le_mul_left _ hln
  nlinarith [h24, hcon]

/-- Run words with at most 24 one-runs drop at every Order, given Rhin's bound and the
  range check of `classDropsAt_le_64497106`. -/
theorem runWord_drop_all
    (hX : ∀ x, 1 < x → x ≤ 294401822513350 → ∀ m, Admissible (tBits x m) → tStep^[m] x < x)
    (hR : RhinBound 1 14) (rs : List (ℕ × ℕ)) (hpos : ∀ r ∈ rs, 1 ≤ r.1)
    (hk : rs.length ≤ 24) (hA : Admissible (runWord rs)) (hc : 1 < classId (runWord rs)) :
    rho (runWord rs) < d_23 (runWord rs) * classId (runWord rs) := by
  by_cases hn : 64497107 ≤ order (runWord rs)
  · exact runWord_drop hR rs hpos hk hA hn
  · exact classDropsAt_le_64497106 hX (order (runWord rs)) (by omega) _ hA rfl hc

/-- A word that starts with a ones drops at its class id once n (L^14 + 1) < 2^a - 1, given
  Rhin's bound, at every Order and for any number of runs: rho ≤ n 3^n, and the class id is
  at least 2^a - 1. -/
theorem leadingRun_drop (hR : RhinBound 1 14) (a : ℕ) (r : List Bool)
    (hA : Admissible (List.replicate a true ++ r))
    (ha : order (List.replicate a true ++ r) *
      ((List.replicate a true ++ r).length ^ 14 + 1) < 2 ^ a - 1) :
    rho (List.replicate a true ++ r) <
      d_23 (List.replicate a true ++ r) * classId (List.replicate a true ++ r) := by
  have h1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at ha
    · exact h
  have key := drop_of_run_split [] r a (order (List.replicate a true ++ r)) h1
  simp only [List.nil_append] at key
  have h3 : 3 ^ order (List.replicate a true ++ r) < 2 ^ (List.replicate a true ++ r).length :=
    (seqProduct_lt_one_iff _).1 hA.lt_one
  have hn1 : 1 ≤ order (List.replicate a true ++ r) := by
    rw [order_append, order_replicate_true]; omega
  have hRn := hR _ hn1
  rw [← admissible_length _ hA, one_mul] at hRn
  apply key h3
  · have := rho_le_of_admissible _ hA
    calc _ ≤ _ := this
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  · simp [rho, affineNum]
  · have ho : order ([] : List Bool) = 0 := rfl
    rw [ho, List.length_nil, pow_zero, pow_zero, mul_one, one_mul, d_23]
    obtain ⟨D, hDe⟩ : ∃ D, 2 ^ (List.replicate a true ++ r).length =
        D + 3 ^ order (List.replicate a true ++ r) := ⟨_, (Nat.sub_add_cancel h3.le).symm⟩
    rw [hDe] at hRn ⊢
    rw [Nat.add_sub_cancel] at hRn ⊢
    have hD1 : 1 ≤ D := by omega
    generalize (List.replicate a true ++ r).length ^ 14 = M at hRn ha
    generalize 3 ^ order (List.replicate a true ++ r) = E at hRn ⊢
    generalize order (List.replicate a true ++ r) = n at ha ⊢
    generalize 2 ^ a - 1 = A at ha ⊢
    have g1 : D * (n * (M + 1)) < D * A := Nat.mul_lt_mul_of_pos_left ha (by omega)
    nlinarith [g1, hRn]

/-- rho of a prefix of an admissible word: at most its Order times 3^(Order - 1). -/
theorem rho_prefix_le (p q : List Bool) (hA : Admissible (p ++ q)) :
    rho p ≤ order p * 3 ^ (order p - 1) := by
  apply rho_le_of_steps
  intro k hk
  have hkp : k < p.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hk
    simp at hk
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · rw [h0, pow_zero]; exact Nat.one_le_pow _ _ (by norm_num)
  · have hlt : k < (p ++ q).length := by simp; omega
    have h := hA.prefix_gt k hpos hlt
    rw [one_lt_seqProduct_iff, List.length_take, min_eq_left hlt.le,
      List.take_append_of_le_length hkp.le] at h
    exact h.le

/-- A run of a ones after a prefix p (Order o, length P) drops the word at its class id once
  n (L^14 + 1) 3^o < 2^P (2^a - 1), given Rhin's bound, at every Order and for any number of
  runs: the level 3^o/2^P where the run starts, times n (L^14 + 1), must stay below 2^a - 1. -/
theorem anyRun_drop (hR : RhinBound 1 14) (p r : List Bool) (a : ℕ)
    (hA : Admissible (p ++ List.replicate a true ++ r))
    (ha : order (p ++ List.replicate a true ++ r) *
      ((p ++ List.replicate a true ++ r).length ^ 14 + 1) * 3 ^ order p <
        2 ^ p.length * (2 ^ a - 1)) :
    rho (p ++ List.replicate a true ++ r) <
      d_23 (p ++ List.replicate a true ++ r) * classId (p ++ List.replicate a true ++ r) := by
  have h1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at ha
    · exact h
  have hord : order (p ++ List.replicate a true ++ r) = order p + a + order r := by
    rw [order_append, order_append, order_replicate_true]
  have h3 : 3 ^ order (p ++ List.replicate a true ++ r) <
      2 ^ (p ++ List.replicate a true ++ r).length :=
    (seqProduct_lt_one_iff _).1 hA.lt_one
  have hRn := hR (order (p ++ List.replicate a true ++ r)) (by omega)
  rw [← admissible_length _ hA, one_mul] at hRn
  apply drop_of_run_split p r a (order (p ++ List.replicate a true ++ r)) h1 h3
  · have := rho_le_of_admissible _ hA
    calc _ ≤ _ := this
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  · have hp := rho_prefix_le p (List.replicate a true ++ r) (by rwa [← List.append_assoc])
    calc rho p ≤ order p * 3 ^ (order p - 1) := hp
      _ ≤ order (p ++ List.replicate a true ++ r) * 3 ^ order p :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  · rw [d_23]
    obtain ⟨D, hDe⟩ : ∃ D, 2 ^ (p ++ List.replicate a true ++ r).length =
        D + 3 ^ order (p ++ List.replicate a true ++ r) := ⟨_, (Nat.sub_add_cancel h3.le).symm⟩
    rw [hDe] at hRn ⊢
    rw [Nat.add_sub_cancel] at hRn ⊢
    generalize (p ++ List.replicate a true ++ r).length ^ 14 = M at hRn ha
    generalize 3 ^ order (p ++ List.replicate a true ++ r) = E at hRn ⊢
    generalize order (p ++ List.replicate a true ++ r) = n at ha ⊢
    generalize 2 ^ p.length * (2 ^ a - 1) = QA at ha ⊢
    generalize 3 ^ order p = T at ha ⊢
    have hD : 1 ≤ D := by
      rcases Nat.eq_zero_or_pos D with h | h
      · subst h; simp at hRn; omega
      · exact h
    have g1 : D * (n * (M + 1) * T) < D * QA := Nat.mul_lt_mul_of_pos_left ha (by omega)
    have g2 : n * (D + E) * T ≤ n * (D + M * D) * T :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    nlinarith [g1, g2]

end AcceleratedCollatz
