import OMAReductions.R_oeis_a395528_R1
import Mathlib

-- Step oeis-a395528.R1.H1: hypothesis H1 of reduction oeis-a395528.R1
-- Credit: @MBimrose
-- Proof: let s = Nat.sqrt (n - 1) and n >= 1.  Then s^2 <= n - 1 < n, so s < sqrt n, and
-- n - 1 < (s + 1)^2, i.e. n <= (s + 1)^2, so sqrt n <= s + 1.  Hence the natural ceiling of
-- sqrt n equals s + 1, the summation ranges 1..ceil(sqrt n) and 1..s+1 coincide, and the
-- integer-range identity gives the statement as posed.  (No sorry, no extra axioms.)

open OMA.R_oeis_a395528_R1 OMA.S_oeis_a395528

namespace OeisA395528CeilSqrt

/-- For `n ≥ 1` the integer part of `sqrt n` is at least `Nat.sqrt (n - 1)`. -/
theorem sqrt_lt_sqrt_pred {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.sqrt (n - 1) : ℕ) : ℝ) < Real.sqrt (n : ℝ) := by
  have hsq : Nat.sqrt (n - 1) ^ 2 ≤ n - 1 := by
    simpa [pow_two] using Nat.sqrt_le (n - 1)
  have hcast : ((Nat.sqrt (n - 1) ^ 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hsq
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    push_cast [Nat.cast_sub hn]
    ring
  have hlt : (((Nat.sqrt (n - 1) : ℕ) : ℝ)) ^ 2 < (n : ℝ) := by
    push_cast at hcast
    linarith
  calc ((Nat.sqrt (n - 1) : ℕ) : ℝ) = Real.sqrt ((((Nat.sqrt (n - 1) : ℕ) : ℝ)) ^ 2) := by
        rw [Real.sqrt_sq (by positivity)]
    _ < Real.sqrt (n : ℝ) := Real.sqrt_lt_sqrt (by positivity) hlt

/-- For `n ≥ 1`, `sqrt n` is at most `Nat.sqrt (n - 1) + 1`. -/
theorem sqrt_le_sqrt_pred_succ {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (n : ℝ) ≤ ((Nat.sqrt (n - 1) + 1 : ℕ) : ℝ) := by
  have hlt : n - 1 < (Nat.sqrt (n - 1) + 1) ^ 2 := by
    simpa [pow_two] using Nat.lt_succ_sqrt (n - 1)
  have hle : n ≤ (Nat.sqrt (n - 1) + 1) ^ 2 := by omega
  rw [Real.sqrt_le_left (by positivity)]
  exact_mod_cast hle

/-- Bridge identity: `⌈sqrt n⌉ = Nat.sqrt (n - 1) + 1` for every `n ≥ 1`. -/
theorem ceil_sqrt_eq {n : ℕ} (hn : 1 ≤ n) : ⌈Real.sqrt (n : ℝ)⌉₊ = Nat.sqrt (n - 1) + 1 := by
  rw [Nat.ceil_eq_iff (by omega : Nat.sqrt (n - 1) + 1 ≠ 0)]
  refine ⟨?_, sqrt_le_sqrt_pred_succ hn⟩
  have hpred : ((Nat.sqrt (n - 1) + 1 : ℕ) - 1) = Nat.sqrt (n - 1) := by omega
  rw [hpred]
  exact sqrt_lt_sqrt_pred hn

end OeisA395528CeilSqrt

theorem OMA.solution : OMA.R_oeis_a395528_R1.H1 := by
  intro h n hn
  rw [OeisA395528CeilSqrt.ceil_sqrt_eq hn]
  exact h n hn
