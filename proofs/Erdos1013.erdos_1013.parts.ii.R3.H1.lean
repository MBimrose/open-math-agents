import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R3
import Mathlib

/-!
Step `Erdos1013.erdos_1013.parts.ii.R3.H1`: the integer bounds give `h₃(j+1)/h₃(j) → 1`.

The integer core says that for every `m` and all large `j`,
`(m+1) |h₃(j+1) - h₃(j)| < h₃(j)`.  Since the right-hand side dominates a nonnegative
left-hand side, `h₃(j) > 0`, and dividing by it gives

  `|h₃(j+1)/h₃(j) - 1| = |h₃(j+1) - h₃(j)| / h₃(j) < 1/(m+1)`.

For a prescribed `ε > 0` take `m` with `1/(m+1) < ε` (any `m > 1/ε` works since then
`1 < ε (m+1)`); the core's threshold `N` then makes the distance to `1` smaller than `ε`.
-/

theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R3.H1 := by
  intro hcore
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
  have hkpos : 0 < k := by
    have : (0 : ℝ) < (k : ℝ) := lt_trans (inv_pos.mpr hε) hk
    exact_mod_cast this
  have hsmall : 1 / ((k : ℝ) + 1) < ε := by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hk1]
    have h1 : (1 : ℝ) < ε * (k : ℝ) := by
      have := mul_lt_mul_of_pos_left hk hε
      rwa [mul_inv_cancel₀ hε.ne'] at this
    nlinarith
  obtain ⟨N, hN⟩ := hcore k
  refine ⟨N, fun j hj => ?_⟩
  have hineq := hN j hj
  -- `h₃(j)` is positive, as it dominates a nonnegative left-hand side
  have habs0 : (0 : ℤ) ≤ |1 * ((Erdos1013.h3 (j + 1) : ℕ) : ℤ) - 1 * ((Erdos1013.h3 j : ℕ) : ℤ)| :=
    abs_nonneg _
  have hkz : (0 : ℤ) < (k : ℤ) + 1 := by
    have : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    linarith
  have hjpos : (0 : ℤ) < 1 * ((Erdos1013.h3 j : ℕ) : ℤ) :=
    lt_of_le_of_lt (mul_nonneg hkz.le habs0) hineq
  have hh3 : 0 < Erdos1013.h3 j := by omega
  -- the integer bound, cast to the reals
  have hR : ((k : ℝ) + 1) *
        |1 * ((Erdos1013.h3 (j + 1) : ℕ) : ℝ) - 1 * ((Erdos1013.h3 j : ℕ) : ℝ)|
      < 1 * ((Erdos1013.h3 j : ℕ) : ℝ) := by
    exact_mod_cast hineq
  have hQ : (0 : ℝ) < 1 * ((Erdos1013.h3 j : ℕ) : ℝ) := by
    have : (0 : ℝ) < (Erdos1013.h3 j : ℝ) := by exact_mod_cast hh3
    linarith
  have hk1R : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.dist_eq]
  have hdiff : ((Erdos1013.h3 (j + 1) : ℕ) : ℝ) / ((Erdos1013.h3 j : ℕ) : ℝ) - 1
      = (1 * ((Erdos1013.h3 (j + 1) : ℕ) : ℝ) - 1 * ((Erdos1013.h3 j : ℕ) : ℝ))
          / (1 * ((Erdos1013.h3 j : ℕ) : ℝ)) := by
    field_simp
  rw [hdiff, abs_div, abs_of_pos hQ]
  have h2 : |1 * ((Erdos1013.h3 (j + 1) : ℕ) : ℝ) - 1 * ((Erdos1013.h3 j : ℕ) : ℝ)|
        / (1 * ((Erdos1013.h3 j : ℕ) : ℝ)) < 1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ hQ hk1R]
    nlinarith [hR]
  linarith
