import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1

/-!
# Step `Erdos626.erdos_626.variants.h_odd_conjecture.R1.H2.R1.H1`

Lower-bound logarithmic bridge for Erdos 626 (odd girth).  The pure-`Nat` integer-power hypothesis

`n ^ (2 * r - (m + 1)) <= h(m,n) ^ (r * (m + 1))`  for every `r >= m + 1`, eventually,

implies the real-power lower bound

`n ^ (2/(m+1) - eps) <= h(m,n)`  eventually, for every `eps > 0`.

Proof.  Pick `r >= m + 1` with `1/r < eps`.  Raise the integer inequality to the positive power
`1/(r(m+1))` (`Real.rpow_le_rpow`).  Using `Real.rpow_mul` and `Real.rpow_natCast` the left side
becomes `n ^ ((2r - (m+1))/(r(m+1))) = n ^ (2/(m+1) - 1/r)`, and the right side becomes
`h ^ ((r(m+1)) * 1/(r(m+1))) = h`.  Since `2/(m+1) - eps <= 2/(m+1) - 1/r` and `n >= 1`, monotonicity
of `n ^ .` finishes.

This file proves only the LOWER-bound half of the `R2.H1` bridge; the upper half is deliberately
omitted, as it is not needed for `R1.H2.R1.H1`.
-/

namespace Erdos626R1H2R1H1Proof

open Filter

theorem bridge :
    OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1.H1 := by
  intro hcore m hm hm5 eps heps
  -- Pick `r >= m + 1` with `1/r < eps`.
  obtain ⟨r0, hr0⟩ := exists_nat_gt (1 / eps)
  set r : ℕ := max r0 (m + 1) with hr_def
  have hrge : m + 1 ≤ r := by rw [hr_def]; exact le_max_right _ _
  have hr0le : r0 ≤ r := by rw [hr_def]; exact le_max_left _ _
  have hr0pos : (0 : ℝ) < (r0 : ℝ) := by
    have h1 : (0 : ℝ) < 1 / eps := by positivity
    exact_mod_cast (lt_trans h1 hr0)
  have hrpos : (0 : ℝ) < (r : ℝ) :=
    lt_of_lt_of_le hr0pos (by exact_mod_cast hr0le)
  have hreps : (1 : ℝ) / (r : ℝ) < eps := by
    have h1 : (1 : ℝ) / (r : ℝ) ≤ 1 / (r0 : ℝ) :=
      one_div_le_one_div_of_le hr0pos (by exact_mod_cast hr0le)
    have h2 : (1 : ℝ) / (r0 : ℝ) < eps := by
      rw [div_lt_iff₀ hr0pos]
      rw [div_lt_iff₀ heps] at hr0
      linarith
    linarith
  obtain ⟨N, hN⟩ := hcore m hm hm5 r hrge
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hint : n ^ (2 * r - (m + 1)) ≤ Erdos626.h m n ^ (r * (m + 1)) := hN n hnN
  have hcast : (n : ℝ) ^ (2 * r - (m + 1)) ≤ (Erdos626.h m n : ℝ) ^ (r * (m + 1)) := by
    exact_mod_cast hint
  have hcast' : (n : ℝ) ^ ((2 * r - (m + 1) : ℕ) : ℝ) ≤
      (Erdos626.h m n : ℝ) ^ ((r * (m + 1) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact hcast
  have hexp_pos : (0 : ℝ) ≤ 1 / ((r : ℝ) * ((m : ℝ) + 1)) := by positivity
  have hstep := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)) _)
    hcast' hexp_pos
  have hcast2 : ((2 * r - (m + 1) : ℕ) : ℝ) = 2 * (r : ℝ) - ((m : ℝ) + 1) := by
    have h2r : (m + 1 : ℕ) ≤ 2 * r := by omega
    rw [Nat.cast_sub h2r]
    push_cast
    ring
  have hcastr : ((r * (m + 1) : ℕ) : ℝ) = (r : ℝ) * ((m : ℝ) + 1) := by
    push_cast
    ring
  have hleft : ((n : ℝ) ^ ((2 * r - (m + 1) : ℕ) : ℝ)) ^
      (1 / ((r : ℝ) * ((m : ℝ) + 1))) = (n : ℝ) ^ (2 / ((m : ℝ) + 1) - 1 / (r : ℝ)) := by
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    congr 1
    rw [hcast2]
    have hne : ((r : ℝ) * ((m : ℝ) + 1)) ≠ 0 := by positivity
    field_simp
  have hright : ((Erdos626.h m n : ℝ) ^ ((r * (m + 1) : ℕ) : ℝ)) ^
      (1 / ((r : ℝ) * ((m : ℝ) + 1))) = (Erdos626.h m n : ℝ) := by
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (Erdos626.h m n : ℝ))]
    rw [hcastr]
    have hne : ((r : ℝ) * ((m : ℝ) + 1)) ≠ 0 := by positivity
    have hone : (r : ℝ) * ((m : ℝ) + 1) * (1 / ((r : ℝ) * ((m : ℝ) + 1))) = 1 := by
      field_simp
    rw [hone, Real.rpow_one]
  have hmain : (n : ℝ) ^ (2 / ((m : ℝ) + 1) - 1 / (r : ℝ)) ≤ (Erdos626.h m n : ℝ) := by
    calc (n : ℝ) ^ (2 / ((m : ℝ) + 1) - 1 / (r : ℝ))
        = ((n : ℝ) ^ ((2 * r - (m + 1) : ℕ) : ℝ)) ^
            (1 / ((r : ℝ) * ((m : ℝ) + 1))) := hleft.symm
      _ ≤ ((Erdos626.h m n : ℝ) ^ ((r * (m + 1) : ℕ) : ℝ)) ^
            (1 / ((r : ℝ) * ((m : ℝ) + 1))) := hstep
      _ = (Erdos626.h m n : ℝ) := hright
  calc (n : ℝ) ^ (2 / ((m : ℝ) + 1) - eps)
      ≤ (n : ℝ) ^ (2 / ((m : ℝ) + 1) - 1 / (r : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
    _ ≤ (Erdos626.h m n : ℝ) := hmain

end Erdos626R1H2R1H1Proof

theorem OMA.solution :
    OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1.H1 :=
  Erdos626R1H2R1H1Proof.bridge
