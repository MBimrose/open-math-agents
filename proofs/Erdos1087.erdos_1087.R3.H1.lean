import OMAReductions.R_Erdos1087_erdos_1087_R3

/-!
Step `H1` of reduction `Erdos1087.erdos_1087.R3` (Erdős Problem 1087): the bridge from the integer
power bounds `f n ^ k ≤ C ^ k * n ^ (3 * k + 1)` (eventually, for every `k ≥ 1`) to the real
asymptotic `f n = O(n ^ (3 + ε))` for every `ε > 0`.

Given `ε > 0` choose `k ≥ 1` with `1 ≤ k * ε`, i.e. `3 * k + 1 ≤ (3 + ε) * k`. For `n ≥ 1` the
map `x ↦ n ^ x` is monotone, so the integer exponent `3 * k + 1` of `n` may be replaced by
`(3 + ε) * k = (3 + ε) · k`; taking `k`-th powers is monotone on the nonnegative reals, so
`(f n) ^ k ≤ (C * n ^ (3 + ε)) ^ k` yields `f n ≤ C * n ^ (3 + ε)` for all large `n`, which is
exactly `f =O[atTop] (· ^ (3 + ε))`.
-/

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R3.H1 := by
  rintro H ε hε
  -- a positive integer `k` with `1 ≤ k * ε`
  have hεpos : (0 : ℝ) < 1 / ε := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)          -- `1 / ε < k`
  have hkR : (0 : ℝ) < (k : ℝ) := lt_trans hεpos hk
  have hk0 : k ≠ 0 := by exact_mod_cast hkR.ne'
  have hkε : (1 : ℝ) ≤ (k : ℝ) * ε := by
    rw [div_lt_iff₀ hε] at hk
    exact le_of_lt hk
  obtain ⟨C, N₀, hC⟩ := H k (Nat.pos_of_ne_zero hk0)
  refine IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  -- the integer hypothesis, cast to `ℝ`
  have hcast : ((Erdos1087.f n : ℝ)) ^ k ≤ ((C : ℝ)) ^ k * ((n : ℝ)) ^ (3 * k + 1) := by
    have h' : ((Erdos1087.f n ^ k : ℕ) : ℝ) ≤ ((C ^ k * n ^ (3 * k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hC n hnN
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using h'
  -- `3 * k + 1 ≤ (3 + ε) * k`, hence the exponent may be raised to `(3 + ε) * k`
  have hexp : ((3 * k + 1 : ℕ) : ℝ) ≤ (3 + ε) * (k : ℝ) := by
    have h3 : (3 : ℝ) * (k : ℝ) + 1 ≤ (3 + ε) * (k : ℝ) := by nlinarith
    push_cast
    linarith
  have hmono : ((n : ℝ)) ^ ((3 * k + 1 : ℕ) : ℝ) ≤ ((n : ℝ)) ^ ((3 + ε) * (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hnR hexp
  -- `(f n) ^ k ≤ (C * n ^ (3 + ε)) ^ k`
  have hkey : ((Erdos1087.f n : ℝ)) ^ k ≤ ((C : ℝ) * ((n : ℝ)) ^ (3 + ε)) ^ k := by
    rw [mul_pow]
    calc ((Erdos1087.f n : ℝ)) ^ k
        ≤ ((C : ℝ)) ^ k * ((n : ℝ)) ^ (3 * k + 1) := hcast
      _ = ((C : ℝ)) ^ k * ((n : ℝ)) ^ ((3 * k + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ ((C : ℝ)) ^ k * ((n : ℝ)) ^ ((3 + ε) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = ((C : ℝ)) ^ k * (((n : ℝ)) ^ (3 + ε)) ^ k := by
            rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
  -- take `k`-th roots of the nonnegative reals
  have hfin : (Erdos1087.f n : ℝ) ≤ (C : ℝ) * ((n : ℝ)) ^ (3 + ε) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) hk0).mp hkey
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  exact hfin
