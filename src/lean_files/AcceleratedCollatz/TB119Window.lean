-- SPDX-License-Identifier: MIT
import AcceleratedCollatz.TGapRatio
import AcceleratedCollatz.TRhoMax

/-!
  The window of B119 (C368, C371). Let c0 be the least class id of Order n, e0 its gap and v0
  its drop value. A start x with an admissible word s of Order n whose gap is at most e0
  satisfies d_23 s * x ≤ 2^|s| e0 + rhoMax n (`window_gap`, from `gap_identity` and
  `rho_le_rhoMax`; a start that does not drop at s lies below that bound too); one whose
  value after |s| steps is at most v0 satisfies 3^n x + 3^n ≤ 2^|s| v0 + 2^n
  (`window_value`, from `tStep_iterate_nForm` and `three_pow_le_rho_add`, for any word). So
  only the starts in a window behind c0 can have a gap or a drop value at most c0's: B119's
  least side at Order n is a finite check.
-/

namespace AcceleratedCollatz

/-- A start whose gap at its admissible word s is at most e lies below the gap window:
    d_23 s * x ≤ 2^|s| e + rhoMax (order s). A start that does not drop there has gap 0 in ℕ
    and d_23 s * x < rho s, so it lies below the window too. -/
theorem window_gap (s : List Bool) (x e : ℕ) (hA : Admissible s) (hs : tBits x s.length = s)
    (he : x - tStep^[s.length] x ≤ e) :
    d_23 s * x ≤ 2 ^ s.length * e + rhoMax (order s) := by
  have hρ := rho_le_rhoMax hA
  rcases le_or_gt (tStep^[s.length] x) x with hy | hy
  · have h := gap_identity s x hA hs hy
    have hm := Nat.mul_le_mul_left (2 ^ s.length) he
    omega
  · have hN := tStep_iterate_nForm s.length x
    rw [hs] at hN
    have hd : 3 ^ order s < 2 ^ s.length := (seqProduct_lt_one_iff s).mp hA.lt_one
    have hm := Nat.mul_lt_mul_of_pos_left hy (by positivity : 0 < 2 ^ s.length)
    unfold d_23
    have : (2 ^ s.length - 3 ^ order s) * x + 3 ^ order s * x = 2 ^ s.length * x := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hd.le]
    nlinarith

/-- A start whose value after the |s| steps of its word s is at most v lies below the value
    window: 3^n x + 3^n ≤ 2^|s| v + 2^n, n = order s. -/
theorem window_value (s : List Bool) (x v : ℕ) (hs : tBits x s.length = s)
    (hv : tStep^[s.length] x ≤ v) :
    3 ^ order s * x + 3 ^ order s ≤ 2 ^ s.length * v + 2 ^ order s := by
  have hN := tStep_iterate_nForm s.length x
  rw [hs] at hN
  have hρ := three_pow_le_rho_add s
  have hm := Nat.mul_le_mul_left (2 ^ s.length) hv
  omega

end AcceleratedCollatz
