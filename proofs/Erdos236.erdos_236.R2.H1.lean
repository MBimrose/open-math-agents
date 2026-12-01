import OMAReductions.R_Erdos236_erdos_236_R2

/-!
Bridge `H1` of reduction `Erdos236.erdos_236.R2` (Erdős Problem 236).

If `M * f n ≤ ⌊log₂ n⌋` eventually for every `M`, then `f = o(log n)`: the integer logarithm is at
most `log n / log 2`, so `f n ≤ log n / (M log 2)`, and `M` can be taken as large as `1 / (c log 2)`.
-/

open Filter Asymptotics

private lemma nat_log_two_le {n : ℕ} (hn : 0 < n) :
    (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hlt : 1 < n ∨ n = 1 := by omega
  rcases hlt with h | h
  · have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      have := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hn)
      exact_mod_cast this
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 n) := by positivity
    have hlog := Real.log_le_log hpos hpow
    rw [Real.log_pow] at hlog
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hl2]
    linarith
  · subst h
    norm_num

theorem OMA.solution : OMA.R_Erdos236_erdos_236_R2.H1 := by
  intro H
  rw [isLittleO_iff]
  intro c hc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 1 ≤ (c : ℝ) * (M : ℝ) * Real.log 2 := by
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (c * Real.log 2))
    have hc2 : (0 : ℝ) < c * Real.log 2 := by positivity
    refine ⟨max M 1, ?_⟩
    have hMge : M ≤ max M 1 := le_max_left _ _
    have h1 : (M : ℝ) ≤ ((max M 1 : ℕ) : ℝ) := by exact_mod_cast hMge
    have : (1 : ℝ) < (max M 1 : ℕ) * (c * Real.log 2) := by
      have := mul_lt_mul_of_pos_right hM hc2
      calc (1 : ℝ) = (1 / (c * Real.log 2)) * (c * Real.log 2) := by field_simp
        _ < (M : ℝ) * (c * Real.log 2) := this
        _ ≤ ((max M 1 : ℕ) : ℝ) * (c * Real.log 2) := by nlinarith
    nlinarith [this]
  obtain ⟨N, hN⟩ := H M
  filter_upwards [eventually_ge_atTop (max N 3)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : 0 < n := by omega
  have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hnR
  have hnat := hN n hnN
  have hcast : (M : ℝ) * (Erdos236.f n : ℝ) ≤ (Nat.log 2 n : ℝ) := by
    have h' : ((M * Erdos236.f n : ℕ) : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at h'
    exact h'
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · rw [h0] at hM
      norm_num at hM
    · exact_mod_cast hpos
  have hfn : (Erdos236.f n : ℝ) ≤ (Nat.log 2 n : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMpos]
    linarith [hcast]
  have hlog2 := nat_log_two_le hn0
  have hbound : (Nat.log 2 n : ℝ) / (M : ℝ) ≤ (Real.log (n : ℝ) / Real.log 2) / (M : ℝ) := by
    apply div_le_div_of_nonneg_right hlog2 (le_of_lt hMpos)
  have hinv : (1 : ℝ) / ((M : ℝ) * Real.log 2) ≤ c := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) * Real.log 2)]
    nlinarith [hM]
  have hratio : (Real.log (n : ℝ) / Real.log 2) / (M : ℝ) ≤ c * Real.log (n : ℝ) := by
    have heq : (Real.log (n : ℝ) / Real.log 2) / (M : ℝ)
        = Real.log (n : ℝ) * (1 / ((M : ℝ) * Real.log 2)) := by
      field_simp
    rw [heq]
    calc Real.log (n : ℝ) * (1 / ((M : ℝ) * Real.log 2))
        ≤ Real.log (n : ℝ) * c := mul_le_mul_of_nonneg_left hinv (le_of_lt hlogn)
      _ = c * Real.log (n : ℝ) := by ring
  have hnonneg : (0 : ℝ) ≤ (Erdos236.f n : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_of_pos hlogn]
  exact le_trans hfn (le_trans hbound hratio)
