import OMAReductions.R_Erdos1095_erdos_1095_variants_log_equivalent_R2

-- Step Erdos1095.erdos_1095.variants.log_equivalent.R2.H1: hypothesis H1 (the bridge) of the merged
-- reduction Erdos1095.erdos_1095.variants.log_equivalent.R2
-- Credit: @MBimrose
-- Reduction and statement reused from the merged reduction ...log_equivalent.R2 by @dogaozden.

/-!
# Erdős Problem 1095 (log-equivalent form) — step R2.H1: the integer-log bridge

Proves `OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R2.H1`: if for all large `k`
`(⌊log₂ g k⌋+1)(⌊log₂ k⌋+1) ≤ C k` and `k ≤ C ⌊log₂ g k⌋ ⌊log₂ k⌋`, then
`log (g k) =Θ (k / log k)`.  The estimates used are `2^L ≤ m < 2^(L+1)` in the form
`L log 2 ≤ log m < (L+1) log 2`, giving `log(g k) ≤ C (log 2)² k/log k` and
`log(g k) ≥ (log 2)² k/(C log k)`.  The integer core (`H2`) is NOT proved here.
-/

open Filter Real Asymptotics
open scoped Asymptotics Topology



theorem OMA.solution : OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R2.H1 := by
  rintro ⟨C, K, hCK⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCpos : (0 : ℝ) < (C : ℝ) := by
    rcases Nat.eq_zero_or_pos C with h | h
    · exfalso
      have h0 := (hCK (K + 1) (by omega)).2
      rw [h] at h0
      simp only [zero_mul] at h0
      omega
    · exact_mod_cast h
  -- the hypothesis gives, for k ≥ K, both integer-log bounds
  set N : ℕ := max K 4 with hN
  have hA : ∀ k ≥ N, (Nat.log 2 (Erdos1095.g k) + 1) * (Nat.log 2 k + 1) ≤ C * k :=
    fun k hk => (hCK k (le_trans (le_max_left _ _) hk)).1
  have hB : ∀ k ≥ N, k ≤ C * Nat.log 2 (Erdos1095.g k) * Nat.log 2 k :=
    fun k hk => (hCK k (le_trans (le_max_left _ _) hk)).2
  constructor
  · -- upper: log (g k) = O (k / log k)
    refine Asymptotics.IsBigO.of_bound ((C : ℝ) * (Real.log 2) ^ 2) ?_
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    have hkK : K ≤ k := le_trans (le_max_left K 4) hk
    have hk4 : 4 ≤ k := le_trans (le_max_right K 4) hk
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos hk1
    -- log (g k) < (Lg + 1) * log 2
    have hglt : Real.log (Erdos1095.g k : ℝ) < ((Nat.log 2 (Erdos1095.g k) : ℝ) + 1) * Real.log 2 := by
      have hm : ((Erdos1095.g k : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.log 2 (Erdos1095.g k) + 1) := by
        have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (Erdos1095.g k)
        exact_mod_cast this
      rcases Nat.eq_zero_or_pos (Erdos1095.g k) with h0 | hp
      · rw [h0]
        simp only [Nat.cast_zero, Real.log_zero]
        positivity
      · calc Real.log (Erdos1095.g k : ℝ) < Real.log ((2 : ℝ) ^ (Nat.log 2 (Erdos1095.g k) + 1)) :=
              Real.log_lt_log (by exact_mod_cast hp) hm
          _ = ((Nat.log 2 (Erdos1095.g k) : ℝ) + 1) * Real.log 2 := by
              rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    -- log k ≤ (Lk + 1) * log 2
    have hkl : Real.log (k : ℝ) ≤ ((Nat.log 2 k : ℝ) + 1) * Real.log 2 := by
      have hm : (k : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 k + 1) := by
        have := (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k).le
        exact_mod_cast this
      calc Real.log (k : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 k + 1)) := Real.log_le_log (by positivity) hm
        _ = ((Nat.log 2 k : ℝ) + 1) * Real.log 2 := by
            rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    -- integer bound, cast to reals
    have hab : ((Nat.log 2 (Erdos1095.g k) : ℝ) + 1) * ((Nat.log 2 k : ℝ) + 1) ≤ (C : ℝ) * k := by
      exact_mod_cast hA k hk
    have hbpos : 0 < ((Nat.log 2 k : ℝ) + 1) := by positivity
    have hbge : Real.log (k : ℝ) / Real.log 2 ≤ ((Nat.log 2 k : ℝ) + 1) := by
      rw [div_le_iff₀ hlog2]; linarith
    have ha_le : ((Nat.log 2 (Erdos1095.g k) : ℝ) + 1) ≤ (C : ℝ) * k / ((Nat.log 2 k : ℝ) + 1) := by
      rw [le_div_iff₀ hbpos]; linarith
    have hdiv_le : (C : ℝ) * k / ((Nat.log 2 k : ℝ) + 1) ≤ (C : ℝ) * k / (Real.log (k : ℝ) / Real.log 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) hbge
    have hfinal : ((Nat.log 2 (Erdos1095.g k) : ℝ) + 1) ≤ (C : ℝ) * k * (Real.log 2) / Real.log (k : ℝ) := by
      refine le_trans ha_le (le_trans hdiv_le ?_)
      field_simp
      linarith
    have hlogle : Real.log (Erdos1095.g k : ℝ) < (C : ℝ) * k * (Real.log 2) ^ 2 / Real.log (k : ℝ) := by
      calc Real.log (Erdos1095.g k : ℝ)
          < ((Nat.log 2 (Erdos1095.g k) : ℝ) + 1) * Real.log 2 := hglt
        _ ≤ ((C : ℝ) * k * (Real.log 2) / Real.log (k : ℝ)) * Real.log 2 := by
            exact mul_le_mul_of_nonneg_right hfinal hlog2.le
        _ = (C : ℝ) * k * (Real.log 2) ^ 2 / Real.log (k : ℝ) := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _),
      abs_of_nonneg (div_nonneg hkpos.le hlogk.le)]
    calc Real.log (Erdos1095.g k : ℝ) ≤ (C : ℝ) * k * (Real.log 2) ^ 2 / Real.log (k : ℝ) := hlogle.le
      _ = (C : ℝ) * (Real.log 2) ^ 2 * ((k : ℝ) / Real.log (k : ℝ)) := by ring
  · -- lower: (k / log k) = O log (g k)
    refine Asymptotics.IsBigO.of_bound ((C : ℝ) / (Real.log 2) ^ 2) ?_
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    have hkK : K ≤ k := le_trans (le_max_left K 4) hk
    have hk4 : 4 ≤ k := le_trans (le_max_right K 4) hk
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos hk1
    -- Lg ≥ 1 and Lk ≥ 1
    have hBk : k ≤ C * Nat.log 2 (Erdos1095.g k) * Nat.log 2 k := hB k hk
    have hLg1 : 1 ≤ Nat.log 2 (Erdos1095.g k) := by
      rcases Nat.eq_zero_or_pos (Nat.log 2 (Erdos1095.g k)) with h | h
      · rw [h] at hBk
        have : C * 0 * Nat.log 2 k = 0 := by ring
        rw [this] at hBk
        omega
      · exact h
    have hgk2 : 2 ≤ Erdos1095.g k := by
      have := Nat.pow_log_le_self 2 (x := Erdos1095.g k) (by
        intro h0
        rw [h0] at hLg1
        simp at hLg1)
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Nat.log 2 (Erdos1095.g k) := by
            exact Nat.pow_le_pow_right (by norm_num) hLg1
        _ ≤ Erdos1095.g k := by
            exact Nat.pow_log_le_self 2 (x := Erdos1095.g k) (by
              intro h0
              have := hLg1
              rw [h0] at this
              simp at this)
    -- Lg * log 2 ≤ log (g k)
    have hgle : (Nat.log 2 (Erdos1095.g k) : ℝ) * Real.log 2 ≤ Real.log (Erdos1095.g k : ℝ) := by
      have hm : (2 : ℝ) ^ Nat.log 2 (Erdos1095.g k) ≤ (Erdos1095.g k : ℝ) := by
        have := Nat.pow_log_le_self 2 (x := Erdos1095.g k) (by omega)
        exact_mod_cast this
      calc (Nat.log 2 (Erdos1095.g k) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ Nat.log 2 (Erdos1095.g k)) := by
            rw [Real.log_pow]
        _ ≤ Real.log (Erdos1095.g k : ℝ) := Real.log_le_log (by positivity) hm
    -- Lk * log 2 ≤ log k
    have hLkle : (Nat.log 2 k : ℝ) * Real.log 2 ≤ Real.log (k : ℝ) := by
      have hm : (2 : ℝ) ^ Nat.log 2 k ≤ (k : ℝ) := by
        have := Nat.pow_log_le_self 2 (x := k) (by omega)
        exact_mod_cast this
      calc (Nat.log 2 k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ Nat.log 2 k) := by
            rw [Real.log_pow]
        _ ≤ Real.log (k : ℝ) := Real.log_le_log (by positivity) hm
    -- so k ≤ C * Lg * (log k / log 2), i.e. Lg ≥ k log 2 /(C log k)
    have hBk' : (k : ℝ) ≤ (C : ℝ) * (Nat.log 2 (Erdos1095.g k) : ℝ) * ((Nat.log 2 k : ℝ)) := by
      exact_mod_cast hBk
    have hLk_nonneg : (0 : ℝ) ≤ (Nat.log 2 k : ℝ) := Nat.cast_nonneg _
    -- Lg * (Lk log 2) ≤ Lg * log k
    have hstep : (k : ℝ) * Real.log 2 ≤ (C : ℝ) * (Nat.log 2 (Erdos1095.g k) : ℝ) * Real.log (k : ℝ) := by
      have h1 : (C : ℝ) * (Nat.log 2 (Erdos1095.g k) : ℝ) * ((Nat.log 2 k : ℝ) * Real.log 2)
          ≤ (C : ℝ) * (Nat.log 2 (Erdos1095.g k) : ℝ) * Real.log (k : ℝ) := by
        have : (0 : ℝ) ≤ (C : ℝ) * (Nat.log 2 (Erdos1095.g k) : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left hLkle this
      have h2 : (k : ℝ) * Real.log 2 ≤ (C : ℝ) * (Nat.log 2 (Erdos1095.g k) : ℝ) * ((Nat.log 2 k : ℝ) * Real.log 2) := by
        have := mul_le_mul_of_nonneg_right hBk' hlog2.le
        calc (k : ℝ) * Real.log 2 ≤ ((C : ℝ) * (Nat.log 2 (Erdos1095.g k) : ℝ) * (Nat.log 2 k : ℝ)) * Real.log 2 := this
          _ = _ := by ring
      exact le_trans h2 h1
    have hLglower : (k : ℝ) * Real.log 2 / ((C : ℝ) * Real.log (k : ℝ)) ≤ (Nat.log 2 (Erdos1095.g k) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      calc (k : ℝ) * Real.log 2 ≤ (C : ℝ) * (Nat.log 2 (Erdos1095.g k) : ℝ) * Real.log (k : ℝ) := hstep
        _ = (Nat.log 2 (Erdos1095.g k) : ℝ) * ((C : ℝ) * Real.log (k : ℝ)) := by ring
    have hlogglower : (k : ℝ) * Real.log 2 / ((C : ℝ) * Real.log (k : ℝ)) * Real.log 2 ≤ Real.log (Erdos1095.g k : ℝ) := by
      have := mul_le_mul_of_nonneg_right hLglower hlog2.le
      calc (k : ℝ) * Real.log 2 / ((C : ℝ) * Real.log (k : ℝ)) * Real.log 2
          ≤ (Nat.log 2 (Erdos1095.g k) : ℝ) * Real.log 2 := this
        _ ≤ Real.log (Erdos1095.g k : ℝ) := hgle
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _),
      abs_of_nonneg (div_nonneg hkpos.le hlogk.le)]
    calc (k : ℝ) / Real.log (k : ℝ)
        = ((C : ℝ) / (Real.log 2) ^ 2) * ((k : ℝ) * Real.log 2 / ((C : ℝ) * Real.log (k : ℝ)) * Real.log 2) := by
          field_simp
      _ ≤ ((C : ℝ) / (Real.log 2) ^ 2) * Real.log (Erdos1095.g k : ℝ) := by
          have hpos : (0 : ℝ) ≤ (C : ℝ) / (Real.log 2) ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left hlogglower hpos
