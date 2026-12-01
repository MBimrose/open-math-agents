import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R3
import Mathlib

/-!
Step `Erdos542.erdos_542.variants.one_add_little_o.R3.H1`: the fixed-error family
`sum_{a in A} 1/a <= 1 + 1/(k+1)` for every `k` gives an error term `o -> 0`.

Argument (an explicit diagonal construction). The hypothesis gives, for each index `k`, a cut-off `T k`
such that every lcm-free `A` inside `[1, n]` with `n >= T k` satisfies the bound with error `1/(k+1)`.
Build the inverse of the cut-off family:

* `U k = max (T k) (k+1)`, so `T k <= U k` and `k+1 <= U k`;
* `K n = Nat.findGreatest (fun k => U k <= n) n`, the largest index below `n` whose cut-off has been
  reached. It is defined past `U 0` and unbounded, because for `n >= max (U k) k` the index `k` is
  admissible;
* `o n = 1 / (K n + 1)`.

Then `o n -> 0` because `K n -> infinity`. And at `n >= U 0` the index `K n` is admissible, i.e.
`U (K n) <= n`, hence `T (K n) <= n`, so the hypothesis applies at `k = K n` and gives exactly

    sum_{a in A} 1/a <= 1 + 1/(K n + 1) = 1 + o n

for every lcm-free `A` inside `[1, n]`. The hypothesis stays entirely in place: what is proved here is
only the conversion of a family of fixed errors `1/(k+1)` into a single error sequence tending to zero.
No monotonicity of `U` is needed, only that each `U k` is an admissible cut-off.
-/

namespace OMA.Erdos542Diagonal

open Filter
open scoped Topology

theorem bridge : OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3.H1 := by
  classical
  intro h
  set T : ℕ → ℕ := fun k => Classical.choose (h k) with hTdef
  have hT : ∀ k n : ℕ, T k ≤ n → ∀ A : Finset ℕ, Erdos542.IsLcmFree n A →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + 1 / ((k : ℝ) + 1) := by
    intro k
    exact Classical.choose_spec (h k)
  set U : ℕ → ℕ := fun k => max (T k) (k + 1) with hUdef
  set K : ℕ → ℕ := fun n => Nat.findGreatest (fun k => U k ≤ n) n with hKdef
  set o : ℕ → ℝ := fun n =>
    if U 0 ≤ n then 1 / ((K n : ℝ) + 1) else ∑ a ∈ Finset.Icc 1 n, (1 : ℝ) / a with hOdef
  have hKspec : ∀ n : ℕ, U 0 ≤ n → U (K n) ≤ n := by
    intro n hn
    exact Nat.findGreatest_spec (P := fun k => U k ≤ n) (Nat.zero_le n) hn
  have hKunbounded : ∀ k : ℕ, ∃ a : ℕ, ∀ n : ℕ, a ≤ n → k ≤ K n := by
    intro k
    refine ⟨max (U k) k, fun n hn => ?_⟩
    exact Nat.le_findGreatest (le_trans (le_max_right _ _) hn) (le_trans (le_max_left _ _) hn)
  have hKtop : Tendsto K atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro k
    obtain ⟨a, ha⟩ := hKunbounded k
    exact ⟨a, fun n hn => ha n hn⟩
  refine ⟨o, ?_, ?_⟩
  · have hbase : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine (hbase.comp hKtop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (U 0)] with n hn
    simp only [Function.comp_apply, hOdef, if_pos hn]
  · intro n A hA
    by_cases hn : U 0 ≤ n
    · have hKs : U (K n) ≤ n := hKspec n hn
      have hTn : T (K n) ≤ n := le_trans (le_max_left (T (K n)) (K n + 1)) hKs
      have hres := hT (K n) n hTn A hA
      simpa only [hOdef, if_pos hn] using hres
    · -- below the first cut-off the error is the whole reciprocal sum, which dominates A
      have hsub : ∑ a ∈ A, (1 : ℝ) / a ≤ ∑ a ∈ Finset.Icc 1 n, (1 : ℝ) / a :=
        Finset.sum_le_sum_of_subset_of_nonneg hA.1 (fun x _ _ => by positivity)
      have hnonneg : (0 : ℝ) ≤ ∑ a ∈ Finset.Icc 1 n, (1 : ℝ) / a := by positivity
      have hbase : (0 : ℝ) ≤ ∑ a ∈ Finset.Icc 1 n, (1 : ℝ) / a := hnonneg
      simpa only [hOdef, if_neg hn] using le_trans hsub (le_add_of_nonneg_left (by linarith : (0:ℝ) ≤ 1))

end OMA.Erdos542Diagonal

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3.H1 :=
  OMA.Erdos542Diagonal.bridge
