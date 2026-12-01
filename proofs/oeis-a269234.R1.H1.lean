import OMAReductions.R_oeis_a269234_R1
import Mathlib

/-!
Step `oeis-a269234.R1.H1`: the density statement with `Nat.log 3` gives the one with `log`.

"Almost always" here means that the counting function `N ↦ #{1 ≤ n ≤ N : Q n}` divided by `N`
tends to `1`. The hypothesis is that `Q₁ n` (`a n < 4 (Nat.log 3 (e n))^2`) holds almost always;
the claim is that `Q₂ n` (`(a n : ℝ) < 4 (log (e n))^2`) holds almost always.

Two ingredients, one pointwise and one about densities.

* Pointwise, `Q₁ n → Q₂ n`: the integer logarithm in base `3` is at most the natural logarithm,
  `Nat.log 3 m ≤ logb 3 m = log m / log 3 ≤ log m`, because `log m ≥ 0` and `log 3 ≥ 1.0986 > 1`
  (`Real.natLog_le_logb`, definition of `logb`, `div_le_self`). Squaring is monotone on `[0, ∞)`,
  so `(Nat.log 3 m)^2 ≤ (log m)^2` and the pointwise implication follows after casting.
* About densities: `{1 ≤ n ≤ N : Q₁ n} ⊆ {1 ≤ n ≤ N : Q₂ n} ⊆ {1, …, N}`, so the three counting
  functions satisfy `c₁(N) ≤ c₂(N) ≤ N`, hence `c₁(N)/N ≤ c₂(N)/N ≤ 1`. The hypothesis says
  `c₁(N)/N → 1`, and a squeeze (`tendsto_of_tendsto_of_tendsto_of_le_of_le'`) against the
  constant function `1` gives `c₂(N)/N → 1`, which is exactly the claim.
-/

open OMA.S_oeis_a269234

private lemma natLog3_le_log (n : ℕ) : (Nat.log 3 n : ℝ) ≤ Real.log (n : ℝ) := by
  have h1 : (Nat.log 3 n : ℝ) ≤ Real.logb 3 (n : ℝ) := by
    simpa using Real.natLog_le_logb n 3
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    have h := Real.log_three_gt_d9
    norm_num at h ⊢
    linarith
  have hn0 : (0 : ℝ) ≤ Real.log (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h]; simp
    · exact Real.log_nonneg (by exact_mod_cast h)
  have h2 : Real.logb 3 (n : ℝ) ≤ Real.log (n : ℝ) := by
    rw [← Real.log_div_log (b := 3) (x := (n : ℝ))]
    exact div_le_self hn0 hlog3
  linarith

private lemma pointwise (n : ℕ) (h : a n < 4 * Nat.log 3 (e n) ^ 2) :
    (a n : ℝ) < 4 * Real.log (e n) ^ 2 := by
  have hcast : (a n : ℝ) < 4 * ((Nat.log 3 (e n) : ℝ)) ^ 2 := by
    have h' : (a n : ℝ) < 4 * ((Nat.log 3 (e n) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_pow] at h'
  have hlog : (Nat.log 3 (e n) : ℝ) ≤ Real.log (e n : ℝ) := natLog3_le_log _
  have hsq : ((Nat.log 3 (e n) : ℝ)) ^ 2 ≤ (Real.log (e n : ℝ)) ^ 2 := by
    have h0 : (0 : ℝ) ≤ (Nat.log 3 (e n) : ℝ) := Nat.cast_nonneg _
    nlinarith
  linarith

theorem OMA.solution : OMA.R_oeis_a269234_R1.H1 := by
  intro h
  have hmono : ∀ N : ℕ, (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧
      a n < 4 * Nat.log 3 (e n) ^ 2} : ℝ) / N ≤
      (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (a n : ℝ) < 4 * Real.log (e n) ^ 2} : ℝ) / N := by
    intro N
    have hsub : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ a n < 4 * Nat.log 3 (e n) ^ 2} ⊆
        {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (a n : ℝ) < 4 * Real.log (e n) ^ 2} := by
      rintro n ⟨h1, h2, h3⟩
      exact ⟨h1, h2, pointwise n h3⟩
    have hc : (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ a n < 4 * Nat.log 3 (e n) ^ 2} : ℝ) ≤
        (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (a n : ℝ) < 4 * Real.log (e n) ^ 2} : ℝ) := by
      have hfin : ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (a n : ℝ) < 4 * Real.log (e n) ^ 2}).Finite :=
        (Set.finite_Icc 1 N).subset (fun n hn => ⟨hn.1, hn.2.1⟩)
      exact_mod_cast Set.ncard_le_ncard hsub hfin
    exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg N)
  have hupper : ∀ N : ℕ, (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧
      (a n : ℝ) < 4 * Real.log (e n) ^ 2} : ℝ) / N ≤ 1 := by
    intro N
    have hsub : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (a n : ℝ) < 4 * Real.log (e n) ^ 2} ⊆ Set.Icc 1 N :=
      fun n hn => ⟨hn.1, hn.2.1⟩
    have hcard : Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (a n : ℝ) < 4 * Real.log (e n) ^ 2} ≤ N := by
      calc Set.ncard _ ≤ Set.ncard (Set.Icc 1 N) := Set.ncard_le_ncard hsub
        _ = N := by simp
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp
    · have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [div_le_one hN']
      exact_mod_cast hcard
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (Filter.Eventually.of_forall hmono) (Filter.Eventually.of_forall hupper)
