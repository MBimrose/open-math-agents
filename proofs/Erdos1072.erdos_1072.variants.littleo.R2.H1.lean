import OMAReductions.R_Erdos1072_erdos_1072_variants_littleo_R2
import Mathlib

/-!
# Bridge step `Erdos1072.erdos_1072.variants.littleo.R2.H1` (Erdős Problem 1072, little-o form)

`Erdos1072`'s little-o variant asks that `c(x) = #{p ≤ x : f(p) = p - 1}` satisfy
`c(x) = o(x / log x)`.  This file proves the reduction's bridge `H1`: the integer core
`M * c(x) * (log₂ x + 1) ≤ x` eventually, for every `M`, forces the real limit.

Since `x < 2 ^ (log₂ x + 1)`, we get `log x < (log₂ x + 1) * log 2 < log₂ x + 1`, so the integer
core gives `c(x) * log x < x / M`; taking `M` with `1 < ε * M` yields `c(x) < ε * x / log x`.
-/

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_variants_littleo_R2.H1 := by
  intro H
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 1 < ε * (M : ℝ) := by
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    refine ⟨max M 1, ?_⟩
    have hpos : (0 : ℝ) < ε := hε
    have h1 : 1 / ε < (max M 1 : ℕ) := lt_of_lt_of_le hM (by exact_mod_cast Nat.le_max_left M 1)
    have h2 : ε * (1 / ε) < ε * ((max M 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_left h1 hpos
    have h3 : ε * (1 / ε) = 1 := by field_simp
    linarith
  obtain ⟨N, hN⟩ := H M
  filter_upwards [eventually_ge_atTop (max N 3)] with x hx
  have hxN : N ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  set c : ℕ := ({p | p.Prime ∧ Erdos1072.f p = p - 1} ∩ Set.Icc 0 x).ncard with hc
  have hmain : M * c * (Nat.log 2 x + 1) ≤ x := hN x hxN
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hlogpos : 0 < Real.log (x : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < x)
  have hlog2lt : Real.log 2 < 1 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two
    rwa [Real.log_exp] at h
  have hlogle : Real.log (x : ℝ) < (Nat.log 2 x : ℝ) + 1 := by
    have hpow : (x : ℝ) < (2 : ℝ) ^ (Nat.log 2 x + 1) := by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) x
      exact_mod_cast this
    have h2 := Real.log_lt_log hxR hpow
    rw [Real.log_pow] at h2
    have hcast : ((Nat.log 2 x + 1 : ℕ) : ℝ) = (Nat.log 2 x : ℝ) + 1 := by push_cast; ring
    rw [hcast] at h2
    have hL : (0 : ℝ) ≤ (Nat.log 2 x : ℝ) := by positivity
    nlinarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by nlinarith [hM, hε]
  have hcast : (M : ℝ) * (c : ℝ) * ((Nat.log 2 x : ℝ) + 1) ≤ (x : ℝ) := by
    have h1 : ((M * c * (Nat.log 2 x + 1) : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hmain
    push_cast at h1
    linarith [h1]
  have hcnonneg : (0 : ℝ) ≤ (c : ℝ) := by positivity
  have hden : 0 < (x : ℝ) / Real.log (x : ℝ) := div_pos hxR hlogpos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hcnonneg, abs_of_pos hden]
  have hclog : (c : ℝ) * Real.log (x : ℝ) * (M : ℝ) < (x : ℝ) := by
    nlinarith [hcast, hlogle, hMpos, hcnonneg]
  have hstep : (c : ℝ) < ((x : ℝ) / Real.log (x : ℝ)) / (M : ℝ) := by
    rw [lt_div_iff₀ hMpos, lt_div_iff₀ hlogpos]
    nlinarith [hclog]
  have hinv : 1 / (M : ℝ) < ε := by
    rw [div_lt_iff₀ hMpos]
    nlinarith [hM]
  have hfin : ((x : ℝ) / Real.log (x : ℝ)) / (M : ℝ) ≤ ε * ((x : ℝ) / Real.log (x : ℝ)) := by
    have h1 : ((x : ℝ) / Real.log (x : ℝ)) / (M : ℝ) = (1 / (M : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) := by
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_right hinv.le hden.le
  linarith
