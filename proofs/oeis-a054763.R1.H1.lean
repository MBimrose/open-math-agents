import OMAReductions.R_oeis_a054763_R1
import Mathlib

/-!
Step oeis-a054763.R1.H1: hypothesis H1 of reduction oeis-a054763.R1.

From the integer bounds to the density `1/2`.  Let `Z N` be the number of `k ≤ N` with `a k = 0` and
`f N = Z N / N`.  The integer core says that for every `k` and all large `N`
`(k+1) |2 Z N - N| < 2 N`.  Dividing by `2N > 0` gives

  `|f N - 1/2| = |2 Z N - N| / (2 N) < 1/(k+1)`,

so for every `ε > 0` we choose `k` with `1/(k+1) < ε` and get `|f N - 1/2| < ε` for all large `N`,
which is exactly `f N → 1/2`.  (No sorry, no extra axioms.)
-/

open OMA.R_oeis_a054763_R1 Filter

namespace OeisA054763Density

/-- Difference from the limit, written as a quotient. -/
theorem ratio_sub_half (Z N : ℝ) (hN : N ≠ 0) :
    Z / N - 1 / 2 = (2 * Z - N) / (2 * N) := by
  field_simp

/-- The integer core controls the distance to `1/2`. -/
theorem dist_lt_of_core (Z N : ℝ) (hN : 0 < N) (k : ℕ)
    (h : ((k : ℝ) + 1) * |2 * Z - N| < 2 * N) :
    |Z / N - 1 / 2| < 1 / ((k : ℝ) + 1) := by
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have htwo : (0 : ℝ) < 2 * N := by positivity
  have hkey : |2 * Z - N| < 2 * N / ((k : ℝ) + 1) := by
    rw [lt_div_iff₀ hkpos]
    linarith [h]
  have hquot : |2 * Z - N| / (2 * N) < 1 / ((k : ℝ) + 1) := by
    have h2 : |2 * Z - N| / (2 * N) < (2 * N / ((k : ℝ) + 1)) / (2 * N) :=
      div_lt_div_of_pos_right hkey htwo
    have h3 : ((2 : ℝ) * N / ((k : ℝ) + 1)) / (2 * N) = 1 / ((k : ℝ) + 1) := by
      field_simp
    rwa [h3] at h2
  calc |Z / N - 1 / 2| = |2 * Z - N| / (2 * N) := by
        rw [ratio_sub_half Z N (ne_of_gt hN), abs_div, abs_of_pos htwo]
    _ < 1 / ((k : ℝ) + 1) := hquot

end OeisA054763Density

theorem OMA.solution : OMA.R_oeis_a054763_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- choose `k` with `1/(k+1) < ε`
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) < ε := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((1 : ℝ) / ε)
    refine ⟨k, ?_⟩
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hkpos, div_lt_iff₀ hε] at *
    nlinarith [hk]
  obtain ⟨N₀, hN₀⟩ := h k
  refine ⟨max N₀ 1, ?_⟩
  intro N hN
  have hNge : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hcore := hN₀ N hNge
  set Z : ℕ := (Finset.Icc 1 N).filter (fun k => OMA.S_oeis_a054763.a k = 0) |>.card with hZdef
  have hcoreR : ((k : ℝ) + 1) * |2 * (Z : ℝ) - (N : ℝ)| < 2 * (N : ℝ) := by
    have h3 : ((k : ℝ) + 1) * ((|((2 : ℤ) * (Z : ℤ) - 1 * (N : ℤ))| : ℤ) : ℝ) < 2 * (N : ℝ) := by
      have hc : (((k : ℤ) + 1) * |(2 : ℤ) * (Z : ℤ) - 1 * (N : ℤ)| : ℤ) < ((2 * (N : ℤ) : ℤ)) := hcore
      exact_mod_cast hc
    rw [Int.cast_abs,
      show ((((2 : ℤ) * (Z : ℤ) - 1 * (N : ℤ)) : ℤ) : ℝ) = 2 * (Z : ℝ) - (N : ℝ) by push_cast; ring] at h3
    exact h3
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hdist := OeisA054763Density.dist_lt_of_core (Z : ℝ) (N : ℝ) hNpos k hcoreR
  rw [Real.dist_eq]
  show |((Z : ℝ) / (N : ℝ)) - 1 / 2| < ε
  calc |(Z : ℝ) / (N : ℝ) - 1 / 2| < 1 / ((k : ℝ) + 1) := hdist
    _ < ε := hk
