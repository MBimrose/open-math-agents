import OMAReductions.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1

/-!
# Step `Erdos1030.erdos_1030.R1.H1.R1.H2.R1.H1`

The integer almost-monotonicity of consecutive off-diagonal Ramsey ratios with an explicit
additive error `1/q` implies the epsilon form of that almost-monotonicity. This is the
Fekete-style bookkeeping that turns a rational error bound into an eventual epsilon bound.

Proof: given `delta > 0` pick `q >= 1` with `1/q <= delta` and take the threshold `K` supplied
by the hypothesis (raised to `1` so both index denominators are positive by
`le_classicalRamsey_diag`). Dividing the integer inequality by the positive product
`q * R(m,m) * R(k,k)` gives
`R(m+1,m)/R(m,m) <= R(k+1,k)/R(k,k) + 1/q <= R(k+1,k)/R(k,k) + delta`.
-/

-- Step Erdos1030.erdos_1030.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction
-- Erdos1030.erdos_1030.R1.H1.R1.H2.R1 (credit: @MBimrose)
-- Idea: the integer almost-monotonicity with error 1/q converts into the epsilon form by dividing
-- by the positive product of the two diagonal Ramsey numbers and using 1/q <= delta.

theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1.H1 := by
  intro h δ hδ
  obtain ⟨q, hq1, hqδ⟩ : ∃ q : ℕ, 1 ≤ q ∧ (1 : ℝ) / (q : ℝ) ≤ δ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    refine ⟨max n 1, le_max_right n 1, ?_⟩
    have hpos : (0 : ℝ) < ((max n 1 : ℕ) : ℝ) := by
      have h1 : (0 : ℕ) < max n 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1)
      exact_mod_cast h1
    rw [div_le_iff₀ hpos]
    have hnd : (1 : ℝ) < (n : ℝ) * δ := by
      have h' := mul_lt_mul_of_pos_right hn hδ
      rwa [one_div, inv_mul_cancel₀ (ne_of_gt hδ)] at h'
    have hle : (n : ℝ) ≤ ((max n 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left n 1
    nlinarith
  obtain ⟨K, hK⟩ := h q hq1
  refine ⟨max K 1, fun k m hk hkm => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right K 1) hk
  have hm1 : 1 ≤ m := le_trans hk1 hkm
  have hKk : K ≤ k := le_trans (le_max_left K 1) hk
  have hstep := hK k m hKk hkm
  have hRmm : (0 : ℝ) < (SimpleGraph.classicalRamsey m m : ℝ) := by
    have hb : (0 : ℕ) < SimpleGraph.classicalRamsey m m :=
      lt_of_lt_of_le Nat.zero_lt_one
        (le_trans hm1 (OMA.R_Erdos1030_erdos_1030_R1.le_classicalRamsey_diag hm1))
    exact_mod_cast hb
  have hRkk : (0 : ℝ) < (SimpleGraph.classicalRamsey k k : ℝ) := by
    have hb : (0 : ℕ) < SimpleGraph.classicalRamsey k k :=
      lt_of_lt_of_le Nat.zero_lt_one
        (le_trans hk1 (OMA.R_Erdos1030_erdos_1030_R1.le_classicalRamsey_diag hk1))
    exact_mod_cast hb
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq1)
  have h1q : (1 : ℝ) ≤ δ * (q : ℝ) := by
    rw [div_le_iff₀ hqpos] at hqδ
    exact hqδ
  have hstepR :
      (q : ℝ) * ((SimpleGraph.classicalRamsey (m + 1) m : ℝ) *
        (SimpleGraph.classicalRamsey k k : ℝ)) ≤
        (q : ℝ) * ((SimpleGraph.classicalRamsey (k + 1) k : ℝ) *
          (SimpleGraph.classicalRamsey m m : ℝ)) +
          (SimpleGraph.classicalRamsey m m : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ) := by
    exact_mod_cast hstep
  have hC : (0 : ℝ) ≤ (SimpleGraph.classicalRamsey m m : ℝ) *
      (SimpleGraph.classicalRamsey k k : ℝ) := le_of_lt (mul_pos hRmm hRkk)
  have hindi :
      (SimpleGraph.classicalRamsey m m : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ) / (q : ℝ) ≤
        δ * ((SimpleGraph.classicalRamsey m m : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ)) := by
    rw [div_le_iff₀ hqpos]
    have h3 := mul_le_mul_of_nonneg_left h1q hC
    nlinarith [h3]
  have hdiv :
      (SimpleGraph.classicalRamsey (m + 1) m : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ) ≤
        (SimpleGraph.classicalRamsey (k + 1) k : ℝ) * (SimpleGraph.classicalRamsey m m : ℝ) +
          (SimpleGraph.classicalRamsey m m : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ) / (q : ℝ) := by
    have h3 : ((SimpleGraph.classicalRamsey (m + 1) m : ℝ) *
          (SimpleGraph.classicalRamsey k k : ℝ)) * (q : ℝ) ≤
        ((SimpleGraph.classicalRamsey (k + 1) k : ℝ) * (SimpleGraph.classicalRamsey m m : ℝ) +
          (SimpleGraph.classicalRamsey m m : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ) /
            (q : ℝ)) * (q : ℝ) := by
      field_simp
      linarith [hstepR]
    exact le_of_mul_le_mul_right h3 hqpos
  have hclear :
      (SimpleGraph.classicalRamsey (m + 1) m : ℝ) * (SimpleGraph.classicalRamsey k k : ℝ) ≤
        ((SimpleGraph.classicalRamsey (k + 1) k : ℝ) +
            δ * (SimpleGraph.classicalRamsey k k : ℝ)) *
          (SimpleGraph.classicalRamsey m m : ℝ) := by
    nlinarith [hdiv, hindi]
  rw [div_le_iff₀ hRmm]
  have hexp :
      ((SimpleGraph.classicalRamsey (k + 1) k : ℝ) / (SimpleGraph.classicalRamsey k k : ℝ) + δ) *
          (SimpleGraph.classicalRamsey m m : ℝ) =
        ((SimpleGraph.classicalRamsey (k + 1) k : ℝ) +
            δ * (SimpleGraph.classicalRamsey k k : ℝ)) *
          (SimpleGraph.classicalRamsey m m : ℝ) / (SimpleGraph.classicalRamsey k k : ℝ) := by
    field_simp
  rw [hexp, le_div_iff₀ hRkk]
  exact hclear
