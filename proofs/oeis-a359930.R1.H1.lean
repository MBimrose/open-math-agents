import OMAReductions.R_oeis_a359930_R1
import Mathlib

/-!
Step `oeis-a359930.R1.H1`: the integer core `P(n+1)^n < P(n)^(n+1)` implies
`P(n+1)^(1/(n+1)) < P(n)^(1/n)` for the real, possibly irrational, roots.

The bridge is an equivalence, not only an implication. For `a b : ℕ` and `n ≥ 1`, put
`x = a^(1/(n+1))`, `y = b^(1/n)` and `z = n(n+1) > 0`. Since `x, y ≥ 0`,
`t ↦ t^z` is strictly increasing on `[0, ∞)`, so `x < y ↔ x^z < y^z`
(`Real.rpow_lt_rpow_iff`). Multiplying the exponents,
`x^z = a^((1/(n+1))·n(n+1)) = a^n` and `y^z = b^((1/n)·n(n+1)) = b^(n+1)`
(`Real.rpow_mul`, `Real.rpow_natCast`), so

  `a^(1/(n+1)) < b^(1/n)  ↔  a^n < b^(n+1)`.

That is the whole content: the two real root expressions are compared by raising them to the
common positive power `n(n+1)`, which clears both fractional exponents and turns the comparison
into the integer inequality of the core. `Real.rpow_ofNat` and the cast arithmetic
`(1/(n+1))·n(n+1) = n`, `(1/n)·n(n+1) = n+1` are the only computations involved.
-/

open OMA.R_oeis_a359930_R1

private lemma one_div_mul_succ_cast (n : ℕ) (hn : 0 < n) :
    (1 / ((n : ℝ) + 1)) * ((n : ℝ) * ((n : ℝ) + 1)) = (n : ℝ) := by
  have h : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private lemma one_div_mul_cast (n : ℕ) (hn : 0 < n) :
    (1 / (n : ℝ)) * ((n : ℝ) * ((n : ℝ) + 1)) = ((n + 1 : ℕ) : ℝ) := by
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have h : (n : ℝ) ≠ 0 := by positivity
  field_simp

private lemma rpow_raise_succ (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n) :
    (x ^ (1 / ((n : ℝ) + 1))) ^ ((n : ℝ) * ((n : ℝ) + 1)) = x ^ n := by
  rw [← Real.rpow_mul hx, one_div_mul_succ_cast n hn, Real.rpow_natCast]

private lemma rpow_raise (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n) :
    (x ^ (1 / (n : ℝ))) ^ ((n : ℝ) * ((n : ℝ) + 1)) = x ^ (n + 1) := by
  rw [← Real.rpow_mul hx, one_div_mul_cast n hn, Real.rpow_natCast]

private lemma pow_lt_of_rpow_lt (a b n : ℕ) (hn : 0 < n)
    (h : (a : ℝ) ^ (1 / ((n : ℝ) + 1)) < (b : ℝ) ^ (1 / (n : ℝ))) : a ^ n < b ^ (n + 1) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hz : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) := by positivity
  have hx : (0 : ℝ) ≤ (a : ℝ) ^ (1 / ((n : ℝ) + 1)) := Real.rpow_nonneg (Nat.cast_nonneg a) _
  have hy : (0 : ℝ) ≤ (b : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg b) _
  rw [← Real.rpow_lt_rpow_iff hx hy hz,
    rpow_raise_succ (a : ℝ) (Nat.cast_nonneg a) n hn,
    rpow_raise (b : ℝ) (Nat.cast_nonneg b) n hn] at h
  exact_mod_cast h

private lemma rpow_lt_of_pow_lt (a b n : ℕ) (hn : 0 < n) (hcore : a ^ n < b ^ (n + 1)) :
    (a : ℝ) ^ (1 / ((n : ℝ) + 1)) < (b : ℝ) ^ (1 / (n : ℝ)) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hz : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) := by positivity
  have hx : (0 : ℝ) ≤ (a : ℝ) ^ (1 / ((n : ℝ) + 1)) := Real.rpow_nonneg (Nat.cast_nonneg a) _
  have hy : (0 : ℝ) ≤ (b : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg b) _
  rw [← Real.rpow_lt_rpow_iff hx hy hz,
    rpow_raise_succ (a : ℝ) (Nat.cast_nonneg a) n hn,
    rpow_raise (b : ℝ) (Nat.cast_nonneg b) n hn]
  exact_mod_cast hcore

private theorem bridge_iff (a b n : ℕ) (hn : 0 < n) :
    ((a : ℝ) ^ (1 / ((n : ℝ) + 1)) < (b : ℝ) ^ (1 / (n : ℝ)) ↔ a ^ n < b ^ (n + 1)) :=
  ⟨pow_lt_of_rpow_lt a b n hn, rpow_lt_of_pow_lt a b n hn⟩

open OMA.S_oeis_a359930

theorem OMA.solution : OMA.R_oeis_a359930_R1.H1 := by
  intro h n hn
  exact (bridge_iff (P (n + 1)) (P n) n (by omega)).mpr (h n hn)
