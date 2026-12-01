import OMAReductions.R_GaussCircleProblem_error_isBigO_R1
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# The diagonal bridge for the Gauss circle error term

This file proves step `H1` of the merged reduction `GaussCircleProblem.error_isBigO.R1`:

given the fixed-exponent family `|E r| <= r^(1/2 + 1/(k+1))` eventually for every `k`,
there is an exponent `o : R -> R` with `o -> 0` and `E =O[atTop] (fun r => r^(1/2 + o r))`.

The content is an explicit diagonal construction. Choose a threshold `t k` for each `k`, so
that `|E r| <= r^(1/2 + 1/(k+1))` for `r >= t k`. For a real `r`, let `K r` be the largest
`k <= floor r` whose threshold is already reached, i.e. `t k <= r`. Two properties hold.

* `K` diverges: if `r >= max (t k) k` then `t k <= r` and `k <= floor r`, so maximality gives
`k <= K r`. Hence `o r = 1/(K r + 1)` tends to `0`, being the composition of the sequence
`n |-> 1/(n+1)` with the diverging function `K`.
* the threshold is met at the index itself: for `r >= t 0` the index `K r` is an admissible
index, so `t (K r) <= r` and the fixed-exponent family at `k = K r` gives exactly
`|E r| <= r^(1/2 + o r)`, with big-O constant one.

No monotonicity of the thresholds is needed: taking the pointwise largest admissible index up
to `floor r` makes the index itself admissible while staying unbounded.
-/

open Filter
open scoped Topology

namespace OMA.GaussCircleDiagonal

/-- The diagonal index at `r`: the largest `k <= floor r` with `t k <= r`. -/
private noncomputable def idx (t : ℕ → ℝ) (r : ℝ) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => t k ≤ r) (Nat.floor r)

/-- The index is bounded by the floor of `r`. -/
private lemma idx_le_floor (t : ℕ → ℝ) (r : ℝ) : idx t r ≤ Nat.floor r := by
  classical
  simpa [idx] using Nat.findGreatest_le (P := fun k => t k ≤ r) (Nat.floor r)

/-- The index itself is admissible: its own threshold is reached at `r`. -/
private lemma idx_spec {t : ℕ → ℝ} {r : ℝ} (h0 : t 0 ≤ r) : t (idx t r) ≤ r := by
  classical
  simpa [idx] using
    Nat.findGreatest_spec (P := fun k => t k ≤ r) (m := 0) (n := Nat.floor r) (Nat.zero_le _) h0

/-- Maximality: every admissible index below the floor is at most the index. -/
private lemma le_idx {t : ℕ → ℝ} {r : ℝ} {k : ℕ} (hk : t k ≤ r) (hkr : (k : ℝ) ≤ r) :
    k ≤ idx t r := by
  classical
  simpa [idx] using
    Nat.le_findGreatest (P := fun k => t k ≤ r) (m := k) (n := Nat.floor r)
      (Nat.le_floor hkr) hk

/-- The diagonal index diverges, because the thresholds are eventually all reached. -/
private lemma idx_tendsto (t : ℕ → ℝ) : Tendsto (idx t) atTop atTop := by
  classical
  rw [tendsto_atTop_atTop]
  intro k
  exact ⟨max (t k) (k : ℝ), fun r hr =>
    le_idx (le_trans (le_max_left (t k) (k : ℝ)) hr)
      (le_trans (le_max_right (t k) (k : ℝ)) hr)⟩

/-- The exponent `o r = 1/(K r + 1)` attached to the diagonal index. -/
private noncomputable def errExp (t : ℕ → ℝ) : ℝ → ℝ :=
  fun r => 1 / ((idx t r : ℝ) + 1)

/-- The diagonal exponent tends to zero. -/
private lemma errExp_tendsto (t : ℕ → ℝ) : Tendsto (errExp t) atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (idx_tendsto t)

/-- The diagonal bridge: the fixed-exponent family implies an `o(1)` exponent. -/
private theorem diagonal
    (h : ∀ k : ℕ, ∃ T₀ : ℝ, ∀ r ≥ T₀,
      |GaussCircleProblem.E r| ≤ r ^ ((1 : ℝ) / 2 + 1 / ((k : ℝ) + 1))) :
    ∃ (o : ℝ → ℝ) (_ : Tendsto o atTop (𝓝 0)),
      GaussCircleProblem.E =O[atTop] fun r => r ^ (1 / 2 + o r) := by
  classical
  choose t ht using h
  refine ⟨errExp t, errExp_tendsto t, ?_⟩
  refine Asymptotics.IsBigO.of_bound' ?_
  filter_upwards [eventually_ge_atTop (max (t 0) 1)] with r hr
  have h0 : t 0 ≤ r := le_trans (le_max_left (t 0) 1) hr
  have h1 : (1 : ℝ) ≤ r := le_trans (le_max_right (t 0) 1) hr
  have hrpos : (0 : ℝ) < r := lt_of_lt_of_le one_pos h1
  have hb := ht (idx t r) r (idx_spec h0)
  have hpos : (0 : ℝ) < r ^ (1 / 2 + errExp t r) := Real.rpow_pos_of_pos hrpos _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]
  simpa [errExp] using hb

end OMA.GaussCircleDiagonal

theorem OMA.solution : OMA.R_GaussCircleProblem_error_isBigO_R1.H1 := OMA.GaussCircleDiagonal.diagonal
