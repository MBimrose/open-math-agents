import OMAReductions.R_Exponentials_two_pow_three_pow_transcendental_R1

/-!
# `2 ^ t` / `3 ^ t`: the linear independence input `H2`

`H2` of the merged reduction `Exponentials.two_pow_three_pow_transcendental.R1` is
`∀ t : ℝ, Irrational t → LinearIndependent ℚ ![1, (t : ℂ)] ∧ LinearIndependent ℚ ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)]`.

It splits into two genuinely different assertions:

* `LinearIndependent ℚ ![1, t]` for irrational `t` — a `ℚ`-dependence `a + b * t = 0` with `b ≠ 0`
  would exhibit `t = -a / b` as a rational, contradicting irrationality.
* `LinearIndependent ℚ ![log 2, log 3]` — this is the substantive half. A rational dependence
  `q₀ * log 2 + q₁ * log 3 = 0` with `q₁ ≠ 0` exhibits the ratio `log 3 / log 2` as a rational
  `u = -q₀/q₁ > 0`; clearing denominators writes `u = p / q` with positive naturals `p, q`, so
  `q * log 3 = p * log 2`, and exponentiating gives `3 ^ q = 2 ^ p`, which contradicts unique
  factorisation of the naturals `2` and `3` (`3 ∣ 2 ^ p` forces `3 ∣ 2`). Only Mathlib analysis
  (`Real.exp_log`, `Real.exp_nat_mul`, `Real.log_pos`) and `Nat.Prime.dvd_of_dvd_pow` are used.

This is precisely the linear-independence hypothesis consumed by `main` of the reduction (the
four-exponentials input is then applied to the pair of `ℚ`-independent exponent vectors `(1, t)`
and `(log 2, log 3)`), so the step is not a restatement: it proves the arithmetic independence of
`log 2` and `log 3` that the four-exponentials conjecture needs to see.
-/

namespace OMAExpTwoPowThreePow

/-- If `q * log 3 = p * log 2` with `p, q` positive naturals, then exponentiating gives
`3 ^ q = 2 ^ p`, so `3 ∣ 2 ^ p`, hence `3 ∣ 2`, a contradiction. -/
private theorem log_three_log_two_indep {p q : ℕ} (_hp : 0 < p) (hq : 0 < q)
    (h : (q : ℝ) * Real.log 3 = (p : ℝ) * Real.log 2) : False := by
  have hexp : (3 : ℝ) ^ q = (2 : ℝ) ^ p := by
    have h' : Real.exp ((q : ℝ) * Real.log 3) = Real.exp ((p : ℝ) * Real.log 2) := by rw [h]
    rwa [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h'
  have hnat : (3 : ℕ) ^ q = (2 : ℕ) ^ p := by exact_mod_cast hexp
  have hdvd : (3 : ℕ) ∣ (2 : ℕ) ^ p := by
    rw [← hnat]
    exact dvd_pow_self 3 (Nat.pos_iff_ne_zero.mp hq)
  have h32 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
  omega

/-- A rational dependence `q₀ * log 2 + q₁ * log 3 = 0` with `q₁ ≠ 0` is impossible. -/
private theorem log_two_log_three_rat {q0 q1 : ℚ} (h1 : q1 ≠ 0)
    (h : (q0 : ℝ) * Real.log 2 + (q1 : ℝ) * Real.log 3 = 0) : False := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hq1R : (q1 : ℝ) ≠ 0 := by exact_mod_cast h1
  -- the ratio `u = -q₀/q₁` is rational and `log 3 = u * log 2`
  have hu : Real.log 3 = (-(q0 : ℝ) / (q1 : ℝ)) * Real.log 2 := by
    field_simp
    linarith
  set u : ℚ := -(q0 / q1) with hudef
  have huR : (u : ℝ) = -(q0 : ℝ) / (q1 : ℝ) := by
    rw [hudef]
    push_cast
    ring
  have hu3 : Real.log 3 = (u : ℝ) * Real.log 2 := by rw [huR]; exact hu
  have hupos : 0 < u := by
    have hposR : (0 : ℝ) < (u : ℝ) := by
      have := hu3
      have : (u : ℝ) = Real.log 3 / Real.log 2 := by field_simp; linarith
      rw [this]
      positivity
    exact_mod_cast hposR
  have hnum : 0 < u.num := Rat.num_pos.mpr hupos
  -- clear the denominator: `u.den * log 3 = u.num * log 2`
  have hu_eq : (u : ℝ) = (u.num : ℝ) / (u.den : ℝ) := Rat.cast_def u
  have hpq : (u.den : ℝ) * Real.log 3 = (u.num : ℝ) * Real.log 2 := by
    rw [hu3, hu_eq]
    field_simp
  set p : ℕ := u.num.toNat with hpdef
  set q : ℕ := u.den with hqdef
  have hp_cast : (p : ℝ) = (u.num : ℝ) := by
    rw [hpdef]
    exact_mod_cast (Int.toNat_of_nonneg hnum.le)
  have hq_cast : (q : ℝ) = (u.den : ℝ) := by rw [hqdef]
  have hp0 : 0 < p := by
    have : (0 : ℝ) < (p : ℝ) := by rw [hp_cast]; exact_mod_cast hnum
    exact_mod_cast this
  have hq0 : 0 < q := by rw [hqdef]; exact u.den_pos
  exact log_three_log_two_indep hp0 hq0 (by rw [hq_cast, hp_cast]; exact hpq)

end OMAExpTwoPowThreePow

theorem OMA.solution : OMA.R_Exponentials_two_pow_three_pow_transcendental_R1.H2 := by
  intro t ht
  refine ⟨?_, ?_⟩
  · -- `1, t` are `ℚ`-linearly independent for irrational `t`
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have hR : (g 0 : ℝ) + (g 1 : ℝ) * t = 0 := by
      have h' := congrArg Complex.re hg
      simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def, Complex.log_ofReal_re] using h'
    rcases eq_or_ne (g 1) 0 with h1 | h1
    · have h0R : (g 0 : ℝ) = 0 := by rw [h1] at hR; simpa using hR
      have h0 : g 0 = 0 := by exact_mod_cast h0R
      intro i
      fin_cases i
      · exact h0
      · exact h1
    · exfalso
      have hg1R : (g 1 : ℝ) ≠ 0 := by exact_mod_cast h1
      have ht_eq : t = -(g 0 : ℝ) / (g 1 : ℝ) := by
        field_simp
        linarith
      have ht_rat : t = ((-(g 0 / g 1) : ℚ) : ℝ) := by
        rw [ht_eq]
        push_cast
        ring
      exact ht ⟨-(g 0 / g 1), ht_rat.symm⟩
  · -- `log 2, log 3` are `ℚ`-linearly independent (unique factorisation)
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have hR : (g 0 : ℝ) * Real.log 2 + (g 1 : ℝ) * Real.log 3 = 0 := by
      apply Complex.ofReal_injective
      push_cast
      simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def] using hg
    rcases eq_or_ne (g 1) 0 with h1 | h1
    · have h2 : (g 0 : ℝ) * Real.log 2 = 0 := by rw [h1] at hR; simpa using hR
      have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have h0R : (g 0 : ℝ) = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · exact h
        · exact absurd h hl2
      have h0 : g 0 = 0 := by exact_mod_cast h0R
      intro i
      fin_cases i
      · exact h0
      · exact h1
    · exact (OMAExpTwoPowThreePow.log_two_log_three_rat h1 hR).elim
