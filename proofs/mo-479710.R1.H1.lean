import OMAReductions.R_mo_479710_R1
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic

/-!
# Density `1/2` of ones in the Ehrenfeucht-Mycielski sequence, from integer error bounds

This file proves step `H1` of the merged reduction `mo-479710.R1`. Write `s(n)` for the number
of ones among the first `n + 1` terms of the Ehrenfeucht-Mycielski sequence. The integer core
`H2` says that for every `k` there is `N` with `(k + 1) * |2 * s(n) - n| < 2 * n` for all
`n >= N`; the step asks that this forces `s(n) / n → 1/2`.

The two ingredients are elementary. For `n > 0` the deviation of the ratio from `1/2` is the
integer defect over `2n`,

`s(n) / n - 1/2 = (2 * s(n) - n) / (2 * n)`,

and `2n > 0`, so the absolute value passes through the division. Dividing the integer core by
`2n` and carrying `k + 1` across gives `|2 * s(n) - n| / (2n) < 1/(k+1)`. Since the reals are
Archimedean, every `ε > 0` lies above some `1/(k+1)`, so past the threshold of the integer core
for that `k` (and past `n >= 1`) the deviation is below `ε`, which is the epsilon definition of
`Tendsto` for a real sequence (`Metric.tendsto_atTop`).
-/

open Filter
open scoped Topology

namespace OMA.Mo479710Density

/-- The number of ones among the first `n + 1` terms. -/
private def ones (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), OMA.S_mo_479710.f i

/-- The deviation of `x / n` from `1/2` is the defect `2x - n` divided by `2n`. -/
private lemma ratio_sub_half (x n : ℝ) (hn : 0 < n) : x / n - 1 / 2 = (2 * x - n) / (2 * n) := by
  have hn0 : n ≠ 0 := ne_of_gt hn
  field_simp

/-- The same identity inside an absolute value. -/
private lemma abs_ratio_sub_half (x n : ℝ) (hn : 0 < n) :
    |x / n - 1 / 2| = |2 * x - n| / (2 * n) := by
  rw [ratio_sub_half x n hn, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]

/-- The bridge: the integer core implies the density limit. -/
private theorem density_of_integer_bounds
    (h : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ((k : ℤ) + 1) * |2 * ((ones n : ℕ) : ℤ) - (n : ℤ)| < 2 * (n : ℤ)) :
    Tendsto (fun n : ℕ => (ones n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := h k
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn1
    exact_mod_cast this
  -- the integer core at this `k`, with the literal `1 * n` normalised away
  have hz : ((k : ℤ) + 1) * |2 * ((ones n : ℕ) : ℤ) - (n : ℤ)| < 2 * (n : ℤ) := by
    simpa using hN₀ n (le_trans (le_max_left N₀ 1) hn)
  -- and the same inequality over the reals
  have hzR : ((k : ℝ) + 1) * |2 * (ones n : ℝ) - (n : ℝ)| < 2 * (n : ℝ) := by
    exact_mod_cast hz
  -- divide by the positive `k + 1` and read the quotient as smaller than one
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hdev : |2 * (ones n : ℝ) - (n : ℝ)| / (2 * (n : ℝ)) < 1 / ((k : ℝ) + 1) := by
    rw [lt_div_iff₀ hkpos, div_mul_eq_mul_div, div_lt_one h2n, mul_comm]
    exact hzR
  -- translate back into a distance and close against `1/(k+1) < ε`
  rw [Real.dist_eq, abs_ratio_sub_half _ _ hnpos]
  exact lt_trans hdev hk

end OMA.Mo479710Density

theorem OMA.solution : OMA.R_mo_479710_R1.H1 :=
  fun h => OMA.Mo479710Density.density_of_integer_bounds (by simpa [OMA.Mo479710Density.ones] using h)
