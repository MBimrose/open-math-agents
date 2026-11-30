import OMAReductions.R_Erdos385_erdos_385_variants_lb_R2
import Mathlib

/-!
# Erdős Problem 385 (`F(n) ≥ n + (1 - o(1))√n`), step `R2.H1`

From the integer core — for every `j ≥ 1`, eventually `n ≤ F n` and
`(j-1)² n ≤ j² (F n - n)²` — produce one error sequence `e = o(1)` with
`n + (1 - e n) √n ≤ F n` for every `n`.

The single sequence `e n = max (1 - ((F n : ℝ) - n)/√n) 0` satisfies the `∀ n`
clause by the definition of `max` (no threshold or diagonal argument is needed),
and the core at index `j+1` gives `e n ≤ 1/(j+1)` eventually, so `e = o(1)`.
-/

open Filter Asymptotics

namespace E385Prep

/-- The error sequence, defined so that the `∀ n` inequality holds by construction. -/
noncomputable def e (n : ℕ) : ℝ := max (1 - ((Erdos385.F n : ℝ) - n) / Real.sqrt n) 0

lemma le_e (n : ℕ) : 1 - ((Erdos385.F n : ℝ) - n) / Real.sqrt n ≤ e n := le_max_left _ _

lemma e_nonneg (n : ℕ) : 0 ≤ e n := le_max_right _ _

/-- The `∀ n` inequality needs no hypothesis. -/
lemma ineq (n : ℕ) : (n : ℝ) + (1 - e n) * Real.sqrt n ≤ (Erdos385.F n : ℝ) := by
  have h1 : (1 - e n) ≤ ((Erdos385.F n : ℝ) - n) / Real.sqrt n := by
    have := le_e n; linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, add_zero]
    exact Nat.cast_nonneg _
  · have hpos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hmul : (1 - e n) * Real.sqrt n ≤ (((Erdos385.F n : ℝ) - n) / Real.sqrt n) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
    have hsimp : (((Erdos385.F n : ℝ) - n) / Real.sqrt n) * Real.sqrt n = (Erdos385.F n : ℝ) - n :=
      div_mul_cancel₀ _ (ne_of_gt hpos)
    rw [hsimp] at hmul
    linarith

/-- Cast the integer core to the reals. -/
lemma cast_core {j n : ℕ} (hFn : n ≤ Erdos385.F n)
    (hsq : (j + 1 - 1) ^ 2 * n ≤ (j + 1) ^ 2 * (Erdos385.F n - n) ^ 2) :
    (j : ℝ) ^ 2 * n ≤ ((j : ℝ) + 1) ^ 2 * ((Erdos385.F n : ℝ) - n) ^ 2 := by
  have hsub : ((Erdos385.F n - n : ℕ) : ℝ) = (Erdos385.F n : ℝ) - n := by
    push_cast [hFn]; ring
  have hcast : (((j + 1 - 1) ^ 2 * n : ℕ) : ℝ)
      ≤ (((j + 1) ^ 2 * (Erdos385.F n - n) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hsq
  have hj1 : j + 1 - 1 = j := by omega
  rw [hj1] at hcast
  push_cast [hsub] at hcast
  simpa [add_comm, add_left_comm, add_assoc] using hcast

lemma e_le_of_core {j n : ℕ} (hj : 1 ≤ j) (hn1 : 1 ≤ n)
    (hcore : n ≤ Erdos385.F n ∧ (j + 1 - 1) ^ 2 * n ≤ (j + 1) ^ 2 * (Erdos385.F n - n) ^ 2) :
    e n ≤ 1 / ((j : ℝ) + 1) := by
  obtain ⟨hFn, hsq⟩ := hcore
  have hsqR := cast_core (j := j) hFn hsq
  have hpre : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hden : (0 : ℝ) < ((j : ℝ) + 1) ^ 2 := by positivity
  have hFnn : (0 : ℝ) ≤ (Erdos385.F n : ℝ) - n := by
    have hle : (n : ℝ) ≤ (Erdos385.F n : ℝ) := by exact_mod_cast hFn
    linarith
  have h1 : ((j : ℝ) / ((j : ℝ) + 1)) ^ 2 * n ≤ ((Erdos385.F n : ℝ) - n) ^ 2 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith [hsqR]
  have hcoe : (0 : ℝ) ≤ (j : ℝ) / ((j : ℝ) + 1) := by positivity
  have hrad : (0 : ℝ) ≤ ((j : ℝ) / ((j : ℝ) + 1)) ^ 2 * n := by positivity
  have hsq2 : Real.sqrt (((j : ℝ) / ((j : ℝ) + 1)) ^ 2 * n)
      = (j : ℝ) / ((j : ℝ) + 1) * Real.sqrt n := by
    have hfac : (0 : ℝ) ≤ ((j : ℝ) / ((j : ℝ) + 1)) ^ 2 := by positivity
    rw [Real.sqrt_mul hfac, Real.sqrt_sq hcoe]
  have hsq3 : Real.sqrt (((Erdos385.F n : ℝ) - n) ^ 2) = (Erdos385.F n : ℝ) - n :=
    Real.sqrt_sq hFnn
  have hsqrt_le : (j : ℝ) / ((j : ℝ) + 1) * Real.sqrt n ≤ (Erdos385.F n : ℝ) - n := by
    have hs := Real.sqrt_le_sqrt h1
    rw [hsq2, hsq3] at hs
    exact hs
  have hsqrt_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
  have hdiv : (j : ℝ) / ((j : ℝ) + 1) ≤ ((Erdos385.F n : ℝ) - n) / Real.sqrt n := by
    rw [le_div_iff₀ hsqrt_pos]
    exact hsqrt_le
  have hEq : (1 : ℝ) - (j : ℝ) / ((j : ℝ) + 1) = 1 / ((j : ℝ) + 1) := by
    field_simp
    ring
  have htarget : 1 - ((Erdos385.F n : ℝ) - n) / Real.sqrt n ≤ 1 / ((j : ℝ) + 1) := by
    linarith
  have hnonneg : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
  exact max_le_iff.mpr ⟨htarget, hnonneg⟩


/-- The bridge step `R2.H1`. -/
theorem main : OMA.R_Erdos385_erdos_385_variants_lb_R2.H1 := by
  intro h
  refine ⟨e, ?_, ineq⟩
  refine (Asymptotics.isLittleO_one_iff ℝ).mpr ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (ε⁻¹)
  have hposε : (0 : ℝ) < ε := hε
  have hinv : (0 : ℝ) < ε⁻¹ := inv_pos.mpr hε
  have hj0 : (0 : ℝ) < (j : ℝ) := lt_trans hinv hj
  have hj1 : 1 ≤ j := by exact_mod_cast hj0
  have hjmul : 1 / (j : ℝ) < ε := by
    have h2 : ε * ε⁻¹ < ε * (j : ℝ) := mul_lt_mul_of_pos_left hj hposε
    rw [mul_inv_cancel₀ (ne_of_gt hposε)] at h2
    rw [div_lt_iff₀ hj0]
    exact h2
  obtain ⟨N, hN⟩ := h (j + 1) (by omega)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hb : e n ≤ 1 / ((j : ℝ) + 1) := e_le_of_core (j := j) hj1 hn1 (hN n hnN)
  have hle : 1 / ((j : ℝ) + 1) ≤ 1 / (j : ℝ) := by
    apply one_div_le_one_div_of_le hj0
    have h0 : (0 : ℝ) ≤ (j : ℝ) := le_of_lt hj0
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (e_nonneg n)]
  linarith

end E385Prep


/-- The step `Erdos385.erdos_385.variants.lb.R2.H1`. -/
theorem OMA.solution : OMA.R_Erdos385_erdos_385_variants_lb_R2.H1 := E385Prep.main
