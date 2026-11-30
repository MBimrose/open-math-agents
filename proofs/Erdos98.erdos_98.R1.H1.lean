import OMAReductions.R_Erdos98_erdos_98_R1

/-!
Bridge `H1` of reduction `Erdos98.erdos_98.R1` (Erdős Problem 98).

If `K * n ≤ h n` eventually for every `K`, then `h n / n` tends to infinity.
-/

open Filter

theorem OMA.solution : OMA.R_Erdos98_erdos_98_R1.H1 := by
  intro H
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨K, hK⟩ : ∃ K : ℕ, M ≤ (K : ℝ) := ⟨Nat.ceil M, Nat.le_ceil M⟩
  obtain ⟨N, hN⟩ := H K
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnat := hN n hnN
  have hcast : (K : ℝ) * (n : ℝ) ≤ (Erdos98.h n : ℝ) := by
    have h' : ((K * n : ℕ) : ℝ) ≤ ((Erdos98.h n : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at h'
    exact h'
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [le_div_iff₀ hn0]
  calc M * (n : ℝ) ≤ (K : ℝ) * (n : ℝ) := by nlinarith [le_of_lt hn0]
    _ ≤ (Erdos98.h n : ℝ) := hcast
