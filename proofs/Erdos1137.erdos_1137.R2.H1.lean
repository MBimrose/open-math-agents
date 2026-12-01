import OMAReductions.R_Erdos1137_erdos_1137_R2

/-!
Bridge `H1` of reduction `Erdos1137.erdos_1137.R2` (Erdős Problem 1137).

If `M * P x ≤ G x ^ 2` holds eventually for every `M`, then `P x / G x ^ 2 → 0`: given `ε > 0`
pick `M` with `1 / M < ε` and use the eventual inequality for that `M` (the case `G x = 0` is
harmless because then `P x = 0` as well).
-/

open Filter
open scoped Topology

private lemma ratio_tendsto {P G : ℕ → ℕ}
    (h : ∀ M : ℕ, ∃ N : ℕ, ∀ x : ℕ, N ≤ x → M * P x ≤ (G x) ^ 2) :
    Tendsto (fun x : ℕ => (P x : ℝ) / ((G x : ℝ) ^ 2)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((1 : ℝ) / ε)
  have hhalf : (0 : ℝ) < 1 / ε := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_trans hhalf hM
  have hMlt : (1 : ℝ) / (M : ℝ) < ε := by
    have h1 : (1 : ℝ) / (M : ℝ) < 1 / (1 / ε) := one_div_lt_one_div_of_lt hhalf hM
    rwa [one_div_one_div] at h1
  obtain ⟨N, hN⟩ := h M
  refine ⟨N, fun x hx => ?_⟩
  have hP : (M : ℝ) * (P x : ℝ) ≤ ((G x : ℝ)) ^ 2 := by
    have h' := hN x hx
    have h'' : ((M * P x : ℕ) : ℝ) ≤ (((G x) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h'
    push_cast at h''
    linarith
  have hnonneg : (0 : ℝ) ≤ (P x : ℝ) / ((G x : ℝ) ^ 2) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hle : (P x : ℝ) / ((G x : ℝ) ^ 2) ≤ 1 / (M : ℝ) := by
    rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ ((G x : ℝ)) ^ 2) with h0 | hpos
    · have hG0 : ((G x : ℝ)) ^ 2 = 0 := h0.symm
      have hP0 : (P x : ℝ) = 0 := by nlinarith
      rw [hP0, hG0]
      simp only [zero_div]
      positivity
    · rw [div_le_div_iff₀ hpos hMpos]
      simpa [mul_comm] using hP
  linarith

theorem OMA.solution : OMA.R_Erdos1137_erdos_1137_R2.H1 := by
  intro H
  exact ratio_tendsto H
