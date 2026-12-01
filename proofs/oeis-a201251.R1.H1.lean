import OMAReductions.R_oeis_a201251_R1
import Mathlib

/-!
Step `oeis-a201251.R1.H1`: the integer gap bound `50 (q - p) < (log₃ q)^8` implies the real
estimate `q - p < 0.02 (log q)^8` for consecutive prime-septuplet starts `p < q`.

Proof. `Nat.log 3 q ≤ logb 3 q = log q / log 3` (`Real.natLog_le_logb`), and `log 3 ≥ 1`, so
`log q / log 3 ≤ log q` because `log q ≥ 0` (`div_le_self`). Hence `Nat.log 3 q ≤ log q`. Raising to
the eighth power is monotone on `[0, ∞)` (`pow_le_pow_left₀`), so the integer bound, cast to `ℝ`,
gives `50 · (q - p) < (log q)^8`. Dividing by `50 > 0` and rewriting `1/50 = 0.02` yields
`q - p < 0.02 · (log q)^8`.
-/

open OMA.R_oeis_a201251_R1

theorem OMA.solution : OMA.R_oeis_a201251_R1.H1 := by
  intro h p q hp hq hpq hno
  have hnat := h p q hp hq hpq hno
  -- cast the integer gap bound to `ℝ`
  have hcast : (50 : ℝ) * ((q - p : ℕ) : ℝ) < ((Nat.log 3 q : ℕ) : ℝ) ^ 8 := by
    have h' : ((50 * (q - p) : ℕ) : ℝ) < ((Nat.log 3 q ^ 8 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at h' ⊢
    linarith
  -- `Nat.log 3 q ≤ log q`
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  have hle : ((Nat.log 3 q : ℕ) : ℝ) ≤ Real.log (q : ℝ) := by
    have h1 : ((Nat.log 3 q : ℕ) : ℝ) ≤ Real.logb 3 (q : ℝ) := by
      simpa using Real.natLog_le_logb q 3
    have h2 : Real.logb 3 (q : ℝ) ≤ Real.log (q : ℝ) := by
      rw [Real.logb]
      exact div_le_self (Real.log_natCast_nonneg q) hlog3
    linarith
  have hpow : ((Nat.log 3 q : ℕ) : ℝ) ^ 8 ≤ (Real.log (q : ℝ)) ^ 8 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hle 8
  -- divide by `50` and identify `1/50` with `0.02`
  have hfin : ((q - p : ℕ) : ℝ) < (Real.log (q : ℝ)) ^ 8 / 50 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 50)]
    linarith
  have hconst : (Real.log (q : ℝ)) ^ 8 / 50 = 0.02 * (Real.log (q : ℝ)) ^ 8 := by
    rw [show (0.02 : ℝ) = 1 / 50 by norm_num]
    ring
  rw [hconst] at hfin
  exact hfin
