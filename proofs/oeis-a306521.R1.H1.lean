import OMAReductions.R_oeis_a306521_R1
import Mathlib

/-!
Step `oeis-a306521.R1.H1`: the integer bounds `(k+1)·|4·e(n) − n| < 4·n` for every `k` give
`e(n)/n → 1/4`.

The core gives, for every natural `k`, a threshold after which
`(k+1)·|4 e(n) − n| < 4 n`. The claim is the limit statement `e(n)/n → 1/4`, i.e. for every
`ε > 0` eventually `|e(n)/n − 1/4| < ε`.

This is an epsilon argument in which the family of integer bounds is converted into a single real
threshold. Choose `k` with `1/(k+1) ≤ ε` (take `k = ⌈ε⁻¹⌉`; then `k ≥ ε⁻¹` so `1/(k+1) ≤ ε`).
After the core's threshold, divide `(k+1)|4e(n) − n| < 4n` by `k+1 > 0`:
`|4e(n) − n| < 4n/(k+1)`. Dividing by `4n > 0` (valid since `n ≥ 1`),

  `|e(n)/n − 1/4| = |4e(n) − n| / (4n) < 1/(k+1) ≤ ε`

(the identity is `field_simp` plus `abs_div`). The absolute values pass from `ℤ` to `ℝ` by
`push_cast`, and the `dist` in the limit statement is this absolute value (`Real.dist_eq`). Nothing
else is used: the arithmetic of the core supplies the bound, and the choice of `k` converts its
rational factor into any prescribed `ε`.
-/

open Filter Asymptotics

theorem OMA.solution : OMA.R_oeis_a306521_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ≤ ε := by
    refine ⟨⌈ε⁻¹⌉₊, ?_⟩
    have hc : ε⁻¹ ≤ (⌈ε⁻¹⌉₊ : ℝ) := Nat.le_ceil _
    have hk0 : (0 : ℝ) ≤ (⌈ε⁻¹⌉₊ : ℝ) := Nat.cast_nonneg _
    have hkpos : (0 : ℝ) < (⌈ε⁻¹⌉₊ : ℝ) + 1 := by linarith
    rw [div_le_iff₀ hkpos]
    have h1 : (1 : ℝ) = ε * ε⁻¹ := by field_simp
    nlinarith [hc, hk0, hε, h1]
  obtain ⟨N, hN⟩ := h k
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hb := hN n hnN
  have hbR : ((k : ℝ) + 1) * |4 * (OMA.S_oeis_a306521.e n : ℝ) - (n : ℝ)| < 4 * (n : ℝ) := by
    have h1 : ((((k : ℤ) + 1) * |4 * ((OMA.S_oeis_a306521.e n : ℕ) : ℤ) - 1 * ((n : ℕ) : ℤ)| : ℤ) : ℝ)
        < ((4 * ((n : ℕ) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hb
    push_cast at h1
    simpa using h1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hε4 : |4 * (OMA.S_oeis_a306521.e n : ℝ) - (n : ℝ)| < 4 * (n : ℝ) / ((k : ℝ) + 1) := by
    refine (lt_div_iff₀ hkpos).mpr ?_
    nlinarith [hbR]
  have hbound : |4 * (OMA.S_oeis_a306521.e n : ℝ) - (n : ℝ)| < ε * (4 * (n : ℝ)) := by
    have h2 : 4 * (n : ℝ) / ((k : ℝ) + 1) = (1 / ((k : ℝ) + 1)) * (4 * (n : ℝ)) := by ring
    rw [h2] at hε4
    nlinarith [hε4, hk, mul_nonneg (by linarith : (0:ℝ) ≤ 4 * (n:ℝ)) (by linarith : (0:ℝ) ≤ ε)]
  rw [Real.dist_eq]
  have heq : (OMA.S_oeis_a306521.e n : ℝ) / (n : ℝ) - 1 / 4 =
      (4 * (OMA.S_oeis_a306521.e n : ℝ) - (n : ℝ)) / (4 * (n : ℝ)) := by
    field_simp
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (n : ℝ))]
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ))]
  exact hbound
