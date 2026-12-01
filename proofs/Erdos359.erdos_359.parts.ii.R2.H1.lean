import OMAReductions.R_Erdos359_erdos_359_parts_ii_R2
import Mathlib

-- Credit: @MBimrose

/-!
# Erdős 359 (ii), step R2.H1: the asymptotic forces `A k / k^(1+c) → 0`

Suppose `A k ~ k log k / log log k` and let `c > 0`. Then

`A k / k^(1+c) = (A k / (k log k / log log k)) * (log k / (log log k * k^c))`.

The first factor tends to `1`, because an equivalence of two sequences means their ratio
tends to one. The second factor tends to `0`: it is the product of the two sequences
`(log log k)⁻¹ → 0` and `log k / k^c → 0`, and the latter holds because `log = o(x^c)` for
`c > 0` (`isLittleO_log_rpow_atTop`). Rewriting the two factors into a single quotient
needs `log k ≠ 0` and `log log k ≠ 0`, which hold for `k ≥ 3` (as `e < 3 ≤ k`).
-/

open Filter Asymptotics

namespace MB359

/-- `1 / log log x → 0` along `atTop`. -/
lemma tendsto_inv_log_log : Tendsto (fun x : ℝ => (Real.log (Real.log x))⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)

/-- `log x / x^c → 0` for `c > 0`, from `log = o(x^c)`. -/
lemma tendsto_log_div_rpow (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.log x / x ^ c) atTop (nhds 0) :=
  (isLittleO_log_rpow_atTop hc).tendsto_div_nhds_zero

/-- `log x / (log log x * x^c) → 0` for `c > 0`. -/
lemma tendsto_log_div_loglog_rpow (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.log x / (Real.log (Real.log x) * x ^ c)) atTop (nhds 0) := by
  have hmul : Tendsto (fun x : ℝ => (Real.log (Real.log x))⁻¹ * (Real.log x / x ^ c))
      atTop (nhds 0) := by
    simpa using tendsto_inv_log_log.mul (tendsto_log_div_rpow c hc)
  refine Tendsto.congr' ?_ hmul
  filter_upwards [eventually_gt_atTop (3 : ℝ)] with x hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hl1 : (1 : ℝ) < Real.log x := by
    have h := Real.log_lt_log (Real.exp_pos 1) ((lt_trans Real.exp_one_lt_three hx))
    rwa [Real.log_exp] at h
  have hll : Real.log (Real.log x) ≠ 0 := (Real.log_pos hl1).ne'
  have hr : x ^ c ≠ 0 := (Real.rpow_pos_of_pos hxpos c).ne'
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The same limit along the natural numbers. -/
lemma tendsto_nat_log_div_loglog_rpow (c : ℝ) (hc : 0 < c) :
    Tendsto (fun k : ℕ => Real.log (k : ℝ) / (Real.log (Real.log (k : ℝ)) * (k : ℝ) ^ c))
      atTop (nhds 0) :=
  (tendsto_log_div_loglog_rpow c hc).comp tendsto_natCast_atTop_atTop

/-- For `k ≥ 3` the denominator `k log k / log log k` does not vanish. -/
lemma eventually_ne_zero (k : ℕ) (hk : 3 ≤ k) :
    (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) ≠ 0 := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hexp : Real.exp 1 < (k : ℝ) := Real.exp_one_lt_three.trans_le hk3
  have hl1 : (1 : ℝ) < Real.log (k : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  have hlpos : (0 : ℝ) < Real.log (k : ℝ) := by linarith
  have hll : (0 : ℝ) < Real.log (Real.log (k : ℝ)) := Real.log_pos hl1
  exact div_ne_zero (mul_ne_zero hkpos.ne' hlpos.ne') hll.ne'

/-- For `k > 0` the quotient `(k log k / log log k) / k^(1+c)` equals `log k / (log log k * k^c)`. -/
lemma div_rpow_eq (c : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) / (k : ℝ) ^ (1 + c)
      = Real.log (k : ℝ) / (Real.log (Real.log (k : ℝ)) * (k : ℝ) ^ c) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hr : (k : ℝ) ^ (1 + c) = (k : ℝ) * (k : ℝ) ^ c := by
    rw [Real.rpow_add hkpos, Real.rpow_one]
  have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
  have hrc : (k : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos hkpos c).ne'
  rw [hr, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  field_simp

/-- `(x / y) * (y / z) = x / z` for `y ≠ 0`. -/
lemma div_mul_div_cancel (x y z : ℝ) (hy : y ≠ 0) : x / y * (y / z) = x / z := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc x * y⁻¹ * (y * z⁻¹) = x * (y⁻¹ * y) * z⁻¹ := by ring
    _ = x * z⁻¹ := by rw [inv_mul_cancel₀ hy, mul_one]

theorem solution : OMA.R_Erdos359_erdos_359_parts_ii_R2.H1 := by
  intro h A hA c hc
  have hBne : ∀ᶠ k : ℕ in atTop,
      ((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 3] with k hk
    exact eventually_ne_zero k hk
  have hratio : Tendsto
      (fun k : ℕ => (A k : ℝ) / ((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))))
      atTop (nhds 1) :=
    (isEquivalent_iff_tendsto_one hBne).1 (h A hA)
  have h2 : Tendsto
      (fun k : ℕ => ((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))
        / (k : ℝ) ^ (1 + c)) atTop (nhds 0) := by
    refine Tendsto.congr' ?_ (tendsto_nat_log_div_loglog_rpow c hc)
    filter_upwards [eventually_ge_atTop 3] with k hk
    exact (div_rpow_eq c k (by omega)).symm
  have hprod := hratio.mul h2
  have hzero : (1 : ℝ) * 0 = 0 := by norm_num
  rw [hzero] at hprod
  refine Tendsto.congr' ?_ hprod
  filter_upwards [hBne] with k hk
  exact div_mul_div_cancel (A k)
    ((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) ((k : ℝ) ^ (1 + c)) hk

end MB359

theorem OMA.solution : OMA.R_Erdos359_erdos_359_parts_ii_R2.H1 := MB359.solution
