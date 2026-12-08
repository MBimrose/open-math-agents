-- Builds on proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H3.lean (lefttosolve main).
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2
import Mathlib

/-!
# `H2`: surplus 2-adic valuation for `p ≡ 3 (mod 4)` and odd exponent

For an odd prime `p ≡ 3 (mod 4)` and an odd exponent `e`, we have `2 ≤ (1 + p ^ e).factorization 2`:
the number `1 + p ^ e` is divisible by `2 ^ 2`.

This is the 2-adic LTE law `v₂(x ^ n + y ^ n) = v₂(x + y)` for odd `n`, specialised to `x = p`,
`y = 1` in the case `v₂(p + 1) = 2`. The companion cases are `H1` (even `e`, or `p ≡ 1 (mod 4)`,
where `v₂ = 1`) and `H4` in the ambient reduction.

-- Credit: @MBimrose
-/

namespace OMA.P_Erdos1052_R2_H2_R3_H2_R2_H1_R1_H3_R2_H2

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2

/-- An odd power of an odd prime `p ≡ 3 (mod 4)` is again `3` modulo `4`. -/
theorem pow_mod_four {p e : ℕ} (hp : p % 4 = 3) (he : Odd e) : p ^ e % 4 = 3 := by
  obtain ⟨k, rfl⟩ := he
  have h3 : (3 : ℕ) ^ (2 * k + 1) % 4 = 3 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hstep : (3 : ℕ) ^ (2 * (k + 1) + 1) = 3 ^ (2 * k + 1) * 9 := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
        norm_num
      rw [hstep, Nat.mul_mod, ih]
  rw [Nat.pow_mod, hp]
  exact h3

/-- Four divides `1 + p ^ e` for an odd prime `p ≡ 3 (mod 4)` and odd `e`. -/
theorem four_dvd {p e : ℕ} (hp : p % 4 = 3) (he : Odd e) : (4 : ℕ) ∣ 1 + p ^ e := by
  have hmod : p ^ e % 4 = 3 := pow_mod_four hp he
  have hzero : (1 + p ^ e) % 4 = 0 := by omega
  exact Nat.dvd_of_mod_eq_zero hzero

/-- The `H2` step of the reduction: the 2-adic valuation of `1 + p ^ e` is at least `2`. -/
theorem main : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2.H2 := by
  intro p e hp hp2 hp4 he
  have hdvd : (2 ^ 2 : ℕ) ∣ 1 + p ^ e := by
    simpa using four_dvd hp4 he
  have hne : 1 + p ^ e ≠ 0 := by positivity
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp hdvd



end OMA.P_Erdos1052_R2_H2_R3_H2_R2_H1_R1_H3_R2_H2

/-- `H2`: `2 ≤ (1 + p ^ e).factorization 2` for an odd prime `p ≡ 3 (mod 4)` and odd `e`. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2.H2 :=
  OMA.P_Erdos1052_R2_H2_R3_H2_R2_H1_R1_H3_R2_H2.main

