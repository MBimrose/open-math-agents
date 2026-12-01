import OMAReductions.R_Erdos661_erdos_661_R1_H1_R1
import Mathlib

/-!
Step `Erdos661.erdos_661.R1.H1.R1.H1`: the discrete squared-distance budget is as small as
`ε * n / sqrt (log n)` at every precision `ε > 0`.

Given `ε > 0`, take `k` with `ε k ≥ 1`.  If `(k d)^2 (Nat.log 2 n + 1) ≤ n^2` with `n ≥ 2`, then:

* `n < 2 ^ (Nat.log 2 n + 1)`, so `log n < (Nat.log 2 n + 1) log 2 ≤ Nat.log 2 n + 1`; hence
  `(k d)^2 log n ≤ (k d)^2 (Nat.log 2 n + 1) ≤ n^2`;
* dividing by `k^2` and using `k^2 ≥ 1`, `ε k ≥ 1` gives `d^2 log n ≤ n^2 / k^2 ≤ ε^2 n^2`;
* both sides are nonnegative, so taking square roots (and `sqrt (d^2) = d`, `sqrt (ε^2) = ε`)
  yields `d sqrt (log n) ≤ ε n`, i.e. `d ≤ ε n / sqrt (log n)`.

This is precisely the estimate the Gram-matrix core needs, with the precision `k` produced
explicitly from `ε`.
-/

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R1_H1_R1.H1 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
  have hkpos : 0 < k := by
    have : (0 : ℝ) < (k : ℝ) := lt_trans (inv_pos.mpr hε) hk
    exact_mod_cast this
  have hεk : (1 : ℝ) ≤ ε * (k : ℝ) := by
    have h1 : (1 : ℝ) < ε * (k : ℝ) := by
      have := mul_lt_mul_of_pos_left hk hε
      rwa [mul_inv_cancel₀ hε.ne'] at this
    linarith
  refine ⟨k, hkpos, ?_⟩
  intro n d hn hb
  rcases Nat.eq_zero_or_pos d with hd | hdpos
  · -- `d = 0`: the right-hand side is nonnegative
    subst hd
    have hnn : (0 : ℝ) ≤ (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) :=
      div_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _)
    have hR : (0 : ℝ) ≤ ε * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := mul_nonneg hε.le hnn
    push_cast
    exact hR
  -- the integer inequality, cast to the reals
  have hbR : (((k * d : ℕ) : ℝ)) ^ 2 * (((Nat.log 2 n : ℕ) : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast hb
  have hcastkd : (((k * d : ℕ) : ℝ)) = (k : ℝ) * (d : ℝ) := by push_cast; ring
  -- `n < 2 ^ (Nat.log 2 n + 1)` gives `log n ≤ Nat.log 2 n + 1`
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hpow : n < 2 ^ (Nat.log 2 n).succ := Nat.lt_pow_succ_log_self (by norm_num) n
  have hL1 : Real.log (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
    have hcast : (n : ℝ) < (2 : ℝ) ^ ((Nat.log 2 n).succ) := by exact_mod_cast hpow
    have h1 : Real.log (n : ℝ) < ((Nat.log 2 n).succ : ℕ) * Real.log 2 := by
      have := Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) hcast
      rwa [Real.log_pow] at this
    have hsucc : (((Nat.log 2 n).succ : ℕ) : ℝ) = (Nat.log 2 n : ℝ) + 1 := by push_cast; ring
    have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [hsucc] at h1
    nlinarith
  -- the key squared estimate
  have hkey : ((k : ℝ) * (d : ℝ)) ^ 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [hcastkd] at hbR
    have hmul : ((k : ℝ) * (d : ℝ)) ^ 2 * Real.log (n : ℝ) ≤
        ((k : ℝ) * (d : ℝ)) ^ 2 * ((Nat.log 2 n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hL1 (sq_nonneg _)
    linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hd2 : (d : ℝ) ^ 2 * Real.log (n : ℝ) ≤ ε ^ 2 * (n : ℝ) ^ 2 := by
    have h1 : (k : ℝ) ^ 2 * ((d : ℝ) ^ 2 * Real.log (n : ℝ)) ≤ (n : ℝ) ^ 2 := by
      nlinarith [hkey]
    have h2 : (d : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ 2 / (k : ℝ) ^ 2 :=
      (le_div_iff₀ hk2).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using h1)
    have h3 : (n : ℝ) ^ 2 / (k : ℝ) ^ 2 ≤ ε ^ 2 * (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ hk2]
      have hsq : (1 : ℝ) ≤ (ε * (k : ℝ)) ^ 2 := by nlinarith [hεk]
      calc (n : ℝ) ^ 2 = 1 * (n : ℝ) ^ 2 := by ring
        _ ≤ (ε * (k : ℝ)) ^ 2 * (n : ℝ) ^ 2 := by
            exact mul_le_mul_of_nonneg_right hsq (sq_nonneg (n : ℝ))
        _ = ε ^ 2 * (n : ℝ) ^ 2 * (k : ℝ) ^ 2 := by ring
    linarith
  -- square roots
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hsqrt : (d : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ ε * (n : ℝ) := by
    have h := Real.sqrt_le_sqrt hd2
    rw [Real.sqrt_mul (sq_nonneg (d : ℝ)), Real.sqrt_sq hd0,
      Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le,
      Real.sqrt_sq (Nat.cast_nonneg n)] at h
    linarith
  have hsqrtpos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlogpos
  have hrew : ε * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ)))
      = ε * (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by ring
  rw [hrew, le_div_iff₀ hsqrtpos]
  linarith
