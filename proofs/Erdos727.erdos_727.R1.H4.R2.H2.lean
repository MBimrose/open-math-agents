import OMAReductions.R_Erdos727_erdos_727_R1_H4_R2
import Mathlib

/-!
# Erdős 727, step `R1.H4.R2.H2`: the `p`-adic valuation shift at a short displacement

Step `H2` of the reduction `Erdos727.erdos_727.R1.H4.R2` states: if `p` is prime,
`0 < i`, `2 * i < p` and `p ∣ n + i`, then

`v_p(C(2n, n)) = v_p(n + i) + v_p(C(2(n+i), n+i))`.

Proof idea (entirely multiplicative, no carry bookkeeping). Put

`Q = (n+1) ⋯ (n+i)`, `P = (2n+1) ⋯ (2n+2i)`.

Since `(n+i)! = n! · Q` and `(2(n+i))! = (2n)! · P`, the identity
`C(2m,m) · (m!)^2 = (2m)!` gives, after cancelling `(n!)^2`,

`C(2(n+i), n+i) · Q^2 = C(2n, n) · P`.

Because `p ∣ n+i` and `2i < p`:

* among `n+1, …, n+i` only `n+i` is divisible by `p` (the others are congruent to
  `t - i` with `0 < |t - i| < p`), so `v_p(Q) = v_p(n+i)`;
* among `2n+1, …, 2n+2i` only `2n+2i = 2(n+i)` is divisible by `p` (the others are
  congruent to `t - 2i` with `0 < |t - 2i| < p`), and `p` is odd, so
  `v_p(P) = v_p(2(n+i)) = v_p(n+i)`.

Taking `v_p` of the product identity therefore gives
`v_p(C(2(n+i))) + 2 v_p(n+i) = v_p(C(2n)) + v_p(n+i)`, which is the claim.

Credit: this step file is our own; the reduction `R1.H4.R2` is by the repo author of
`Erdos727.erdos_727.R1.H4.R2`.
-/

open Finset

namespace OMA.E727ValuationShift

/-- In a block `n+1, …, n+i` of length `i < p`, with `p ∣ n+i`, the valuation of the product
is the valuation of its last term. -/
private lemma val_block (n i p : ℕ) (hp : p.Prime) (hi : 0 < i) (h2i : 2 * i < p)
    (hd : p ∣ n + i) :
    (∏ t ∈ Icc 1 i, (n + t)).factorization p = (n + i).factorization p := by
  have hne : ∀ t ∈ Icc 1 i, n + t ≠ 0 := by
    intro t ht
    have := (mem_Icc.mp ht).1
    omega
  rw [Nat.factorization_prod_apply hne]
  refine Finset.sum_eq_single i ?_ ?_
  · intro t ht hti
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdiv
    have hsub : p ∣ (n + i) - (n + t) := Nat.dvd_sub hd hdiv
    have he : (n + i) - (n + t) = i - t := by
      have := (mem_Icc.mp ht).2
      omega
    rw [he] at hsub
    have hpos : 0 < i - t := by
      have := (mem_Icc.mp ht).2
      omega
    exact absurd (Nat.le_of_dvd hpos hsub) (by omega)
  · intro hmem
    exact absurd (mem_Icc.mpr ⟨Nat.succ_le_of_lt hi, le_rfl⟩) hmem

/-- In the block `2n+1, …, 2n+2i` of length `2i < p`, with `p ∣ n+i`, the valuation of the
product is the valuation of `n+i`. -/
private lemma val_block_two (n i p : ℕ) (hp : p.Prime) (hi : 0 < i) (h2i : 2 * i < p)
    (hd : p ∣ n + i) :
    (∏ t ∈ Icc 1 (2 * i), (2 * n + t)).factorization p = (n + i).factorization p := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  have hnd : ¬ p ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by norm_num : 0 < 2) h
    have := hp.two_le
    omega
  have hne : ∀ t ∈ Icc 1 (2 * i), 2 * n + t ≠ 0 := by
    intro t ht
    have := (mem_Icc.mp ht).1
    omega
  rw [Nat.factorization_prod_apply hne]
  have hsum : ∑ t ∈ Icc 1 (2 * i), (2 * n + t).factorization p
      = (2 * n + 2 * i).factorization p := by
    refine Finset.sum_eq_single (2 * i) ?_ ?_
    · intro t ht hti
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdiv
      have hd2 : p ∣ 2 * n + 2 * i := by
        have e : 2 * n + 2 * i = 2 * (n + i) := by ring
        rw [e]
        exact dvd_mul_of_dvd_right hd 2
      have hsub : p ∣ (2 * n + 2 * i) - (2 * n + t) := Nat.dvd_sub hd2 hdiv
      have he : (2 * n + 2 * i) - (2 * n + t) = 2 * i - t := by
        have := (mem_Icc.mp ht).2
        omega
      rw [he] at hsub
      have hpos : 0 < 2 * i - t := by
        have := (mem_Icc.mp ht).2
        omega
      exact absurd (Nat.le_of_dvd hpos hsub) (by omega)
    · intro hmem
      exact absurd (mem_Icc.mpr ⟨by omega, le_rfl⟩) hmem
  rw [hsum]
  have hfac : (2 * n + 2 * i).factorization p = (n + i).factorization p := by
    have hmul : (2 * (n + i)).factorization
        = (2 : ℕ).factorization + (n + i).factorization :=
      Nat.factorization_mul (by norm_num) (by omega)
    have hpt : (2 : ℕ).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hnd
    have hcomp : (2 * (n + i)).factorization p = (n + i).factorization p := by
      have := congrArg (fun f : ℕ →₀ ℕ => f p) hmul
      simpa [hpt] using this
    rwa [show 2 * n + 2 * i = 2 * (n + i) by ring]
  exact hfac

/-- The central-binomial defect of the shift: `C(2(n+i),n+i) · Q^2 = C(2n,n) · P`. -/
private lemma choose_ratio (n i : ℕ) :
    (2 * (n + i)).choose (n + i) * (∏ t ∈ Icc 1 i, (n + t)) ^ 2
      = (2 * n).choose n * ∏ t ∈ Icc 1 (2 * i), (2 * n + t) := by
  set Q : ℕ := ∏ t ∈ Icc 1 i, (n + t) with hQ
  set P : ℕ := ∏ t ∈ Icc 1 (2 * i), (2 * n + t) with hP
  have hfact1 : (2 * (n + i)).factorial = (2 * n).factorial * P := by
    have h := OMA.R_Erdos727_erdos_727_R1.factorial_eq_prod_mul (2 * n) (2 * i)
    rw [hP]
    rw [show 2 * n + 2 * i = 2 * (n + i) by ring] at h
    rw [h, mul_comm]
  have hfact2 : (n + i).factorial = n.factorial * Q := by
    have h := OMA.R_Erdos727_erdos_727_R1.factorial_eq_prod_mul n i
    rw [hQ]
    rw [h, mul_comm]
  have hA : (2 * (n + i)).choose (n + i) * ((n + i).factorial * (n + i).factorial)
      = (2 * (n + i)).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * (n + i)) (k := n + i)
      (by omega : n + i ≤ 2 * (n + i))
    have e : 2 * (n + i) - (n + i) = n + i := by omega
    rw [e] at h
    rw [← h]
    ring
  have hB : (2 * n).choose n * (n.factorial * n.factorial) = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n)
      (by omega : n ≤ 2 * n)
    have e : 2 * n - n = n := by omega
    rw [e] at h
    rw [← h]
    ring
  have hnf : 0 < n.factorial * n.factorial :=
    Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos n)
  refine Nat.mul_right_cancel hnf ?_
  calc ((2 * (n + i)).choose (n + i) * Q ^ 2) * (n.factorial * n.factorial)
      = (2 * (n + i)).choose (n + i) * ((n.factorial * Q) * (n.factorial * Q)) := by
        ring
    _ = (2 * (n + i)).choose (n + i) * ((n + i).factorial * (n + i).factorial) := by
        rw [hfact2]
    _ = (2 * (n + i)).factorial := hA
    _ = (2 * n).factorial * P := hfact1
    _ = ((2 * n).choose n * (n.factorial * n.factorial)) * P := by rw [← hB]
    _ = ((2 * n).choose n * P) * (n.factorial * n.factorial) := by ring

/-- The valuation shift, stated in the namespace of the reduction step. -/
theorem shift_valuation : OMA.R_Erdos727_erdos_727_R1_H4_R2.H2 := by
  intro n i p hp hi h2i hd
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose]
  set Q : ℕ := ∏ t ∈ Icc 1 i, (n + t) with hQ
  set P : ℕ := ∏ t ∈ Icc 1 (2 * i), (2 * n + t) with hP
  have hQne : Q ≠ 0 := by
    rw [hQ]
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro t ht
    have := (mem_Icc.mp ht).1
    omega
  have hPne : P ≠ 0 := by
    rw [hP]
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro t ht
    have := (mem_Icc.mp ht).1
    omega
  have hC1 : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega : n ≤ 2 * n)).ne'
  have hC2 : (2 * (n + i)).choose (n + i) ≠ 0 :=
    (Nat.choose_pos (by omega : n + i ≤ 2 * (n + i))).ne'
  have hratio := choose_ratio n i
  have hv : ((2 * (n + i)).choose (n + i) * Q ^ 2).factorization p
      = ((2 * n).choose n * P).factorization p := by
    rw [hratio]
  have hL : ((2 * (n + i)).choose (n + i) * Q ^ 2).factorization p
      = ((2 * (n + i)).choose (n + i)).factorization p + 2 * Q.factorization p := by
    rw [Nat.factorization_mul hC2 (pow_ne_zero 2 hQne), Nat.factorization_pow]
    simp [Finsupp.coe_add, Pi.add_apply]
  have hR : ((2 * n).choose n * P).factorization p
      = ((2 * n).choose n).factorization p + P.factorization p := by
    rw [Nat.factorization_mul hC1 hPne]
    simp [Finsupp.coe_add, Pi.add_apply]
  have hQv : Q.factorization p = (n + i).factorization p := val_block n i p hp hi h2i hd
  have hPv : P.factorization p = (n + i).factorization p :=
    val_block_two n i p hp hi h2i hd
  rw [hL, hR, hQv, hPv] at hv
  omega

end OMA.E727ValuationShift

/-- **Step `R1.H4.R2.H2`** of the reduction `Erdos727.erdos_727.R1.H4.R2`: the `p`-adic
valuation shift `v_p(C(2n,n)) = v_p(n+i) + v_p(C(2(n+i),n+i))` for `p ∣ n+i`, `2i < p`. -/
theorem OMA.solution : OMA.R_Erdos727_erdos_727_R1_H4_R2.H2 :=
  OMA.E727ValuationShift.shift_valuation
