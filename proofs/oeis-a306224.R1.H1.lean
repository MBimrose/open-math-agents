import OMAReductions.R_oeis_a306224_R1
import Mathlib

/-!
Step `oeis-a306224.R1.H1`: the "root bound" core gives vanishing of `log a(n) / log n`.

The core says that for every positive integer `k` we eventually have `a(n)^k ≤ n`.  Taking
logarithms, `k * log a(n) ≤ log n`, hence `log a(n) / log n ≤ 1/k`.  Since `k` can be chosen
arbitrarily large, any prescribed positive `eps` is beaten by `1/k` for large `n`; and the ratio
is always nonnegative because both `log a(n)` and `log n` are nonnegative (for `n = 0, 1` the
denominator vanishes and Lean's division returns `0`, and `a(n) = 0` gives numerator `0`).

The two one-sided bounds are exactly the characterisation of convergence to `0` in an ordered
topological field (`tendsto_order`): above every negative number eventually, and below every
positive number eventually.
-/

open OMA.S_oeis_a306224

private lemma log_ratio_le_inv (k : ℕ) (hk : 0 < k) (n : ℕ) (hn : 2 ≤ n) (hkn : a n ^ k ≤ n) :
    Real.log (a n : ℝ) / Real.log (n : ℝ) ≤ 1 / (k : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlogN : 0 < Real.log (n : ℝ) := Real.log_pos hnR
  -- logarithm of the core inequality
  have hkey : (k : ℝ) * Real.log (a n : ℝ) ≤ Real.log (n : ℝ) := by
    rcases Nat.eq_zero_or_pos (a n) with hzero | hpos
    · rw [hzero]
      simp only [Nat.cast_zero, Real.log_zero, mul_zero]
      exact Real.log_natCast_nonneg n
    · have hcast : ((a n : ℝ)) ^ k ≤ (n : ℝ) := by
        have h : ((a n ^ k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        rwa [Nat.cast_pow] at h
      have hpowpos : (0 : ℝ) < (a n : ℝ) ^ k := pow_pos (by exact_mod_cast hpos) k
      have hlog := Real.log_le_log hpowpos hcast
      rwa [Real.log_pow] at hlog
  have hstep : Real.log (a n : ℝ) ≤ Real.log (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hkR]
    simpa [mul_comm] using hkey
  rw [div_le_iff₀ hlogN]
  calc Real.log (a n : ℝ) ≤ Real.log (n : ℝ) / (k : ℝ) := hstep
    _ = 1 / (k : ℝ) * Real.log (n : ℝ) := by rw [one_div, div_eq_inv_mul]

theorem OMA.solution : OMA.R_oeis_a306224_R1.H1 := by
  intro hcore
  rw [tendsto_order]
  constructor
  · -- above every negative bound, eventually
    intro b hb
    filter_upwards with n
    have hnum : (0 : ℝ) ≤ Real.log (a n : ℝ) := Real.log_natCast_nonneg (a n)
    have hden : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have : (0 : ℝ) ≤ Real.log (a n : ℝ) / Real.log (n : ℝ) := div_nonneg hnum hden
    linarith
  · -- below every positive bound, eventually
    intro b hb
    obtain ⟨k, hk⟩ := exists_nat_gt b⁻¹
    have hkpos : 0 < k := by
      have : (0 : ℝ) < (k : ℝ) := lt_trans (inv_pos.mpr hb) hk
      exact_mod_cast this
    have hsmall : 1 / (k : ℝ) < b := by
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
      have h1 : (1 : ℝ) < b * (k : ℝ) := by
        have hmul := mul_lt_mul_of_pos_left hk hb
        rwa [mul_inv_cancel₀ (ne_of_gt hb)] at hmul
      rw [div_lt_iff₀ hkR]
      simpa [mul_comm] using h1
    have hcore' : ∀ᶠ n : ℕ in Filter.atTop, a n ^ k ≤ n := hcore k hkpos
    have hlarge : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n := Filter.eventually_atTop.mpr ⟨2, fun n hn => hn⟩
    filter_upwards [hcore', hlarge] with n hkn hn
    exact lt_of_le_of_lt (log_ratio_le_inv k hkpos n hn hkn) hsmall
