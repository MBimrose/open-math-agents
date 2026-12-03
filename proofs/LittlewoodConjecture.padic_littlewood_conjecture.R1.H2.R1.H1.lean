import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1

/-!
# The `p`-adic Littlewood threshold step

Step `LittlewoodConjecture.padic_littlewood_conjecture.R1.H2.R1.H1` (proved here).

## What this file contributes

The deliverable is the top-level lemma **`frequently_le_inv_succ`**:

> if `(k+1) * (n * ‖n α‖) < p ^ padicValNat p n` for arbitrarily large `n`, then
> `n * ‖n‖_p * ‖n α‖ ≤ 1/(k+1)` for arbitrarily large `n`

It is obtained by spending the valuation gain `p ^ v_p n` of the hypothesis to convert archimedean
smallness of `n ‖n α‖` into an explicit ceiling on the sequence whose `liminf` is the target:
`n ‖n‖_p ‖n α‖ = (n ‖n α‖) / p ^ v_p n` (`padicNorm_eq_inv_pow` rewrites the `p`-adic norm), and
`div_le_one_div_of_mul_lt` turns `(k+1) * x < P` into `x / P ≤ 1/(k+1)`. The two sides are *different*
inequalities — the hypothesis bounds `n‖nα‖` by `p^{v_p n}/(k+1)`, the conclusion bounds the product
`n‖n‖_p‖nα‖` — and the file is where the second is obtained from the first.

## Scope (what it does not do)

The Diophantine content is the reduction's `H2` and stays assumed: this file proves the reduction bridge
from `H2`'s integer-threshold form to the target's `liminf = 0` form. It says nothing about counting
solutions of `‖n α‖ < 1/n`, about `p`-adic Littlewood itself, or about badly approximable `α` beyond the
hypothesis it is handed.

## Supporting lemmas

* `exists_threshold` — the target's hypothesis is `∃ ε > 0, ∀ᶠ n, ε ≤ n‖nα‖`, while `H2` consumes the
  integer-threshold form `∃ m ≥ 1, ∃ N, ∀ n ≥ N, 1 ≤ m * (n‖nα‖)`; `m = ⌈ε⁻¹⌉₊ + 1` with `Nat.le_ceil`,
  so `1 ≤ m·ε ≤ m·(n‖nα‖)`. Without it the reduction's `H2` cannot be instantiated, so it is
  load-bearing rather than cosmetic (it is the one place where the target's encoding is converted).
* `padicNorm_eq_inv_pow` — `‖n‖_p = (p ^ padicValNat p n)⁻¹` for `n ≠ 0`, from
  `padicNorm.eq_zpow_of_nonzero`.
* `div_le_one_div_of_mul_lt` — the elementary arithmetic comparison (proved, not cited).
* inside `OMA.solution`: `hu_nonneg` (each factor of the product is nonnegative), `hcob`
  (`atTop.IsCoboundedUnder (· ≥ ·)`, *derived* from `frequently_le_inv_succ` by contradiction, so it is
  the only non-trivial `liminf` obligation), `hle` (`liminf ≤ 1/(k+1)` for every `k`, by
  `Filter.liminf_le_of_frequently_le`, hence `liminf ≤ 0`), and `hge` (`0 ≤ liminf` by
  `Filter.le_liminf_of_le`). Together: `liminf (n * ‖n‖_p * ‖n α‖) = 0`.
-/

open Filter

namespace OMA.PadicLittlewoodStep

/-- An eventual positive lower bound `ε ≤ g n` is the same data as an integer threshold
`1 ≤ m * g n` from some point on.  This is the only encoding conversion in the file; it is
consumed once, in `OMA.solution`. -/
lemma exists_threshold {g : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ n : ℕ in atTop, ε ≤ g n) :
    ∃ m N : ℕ, 1 ≤ m ∧ ∀ n : ℕ, N ≤ n → 1 ≤ (m : ℝ) * g n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨⌈ε⁻¹⌉₊ + 1, N, by omega, fun n hn => ?_⟩
  have hm : ε⁻¹ ≤ ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℝ) := by
    have h1 : ε⁻¹ ≤ ((⌈ε⁻¹⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈ε⁻¹⌉₊ : ℕ) : ℝ) ≤ ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    linarith
  have hone : (1 : ℝ) ≤ ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℝ) * ε := by
    have := mul_le_mul_of_nonneg_right hm (le_of_lt hε)
    rwa [inv_mul_cancel₀ (ne_of_gt hε)] at this
  exact le_trans hone (mul_le_mul_of_nonneg_left (hN n hn) (by positivity))

/-- The real form of the standard `p`-adic norm formula: for `n ≠ 0`,
`‖n‖_p = (p ^ padicValNat p n)⁻¹`.  This is the valuation bookkeeping the step turns on. -/
lemma padicNorm_eq_inv_pow (p n : ℕ) (hn : n ≠ 0) :
    (padicNorm p (n : ℚ) : ℝ) = ((p : ℝ) ^ padicValNat p n)⁻¹ := by
  have hq : padicNorm p (n : ℚ) = ((p : ℚ) ^ padicValNat p n)⁻¹ := by
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hn), ← padicValRat_of_nat,
      zpow_neg, zpow_natCast]
  rw [hq]
  push_cast
  rfl

/-- Elementary arithmetic core: if `K * x < P` with `K > 0`, `P > 0`, `x ≥ 0`, then
`x / P ≤ 1 / K`. -/
lemma div_le_one_div_of_mul_lt {x K P : ℝ} (hK : 0 < K) (hP : 0 < P)
    (h : K * x < P) : x / P ≤ 1 / K := by
  rw [div_le_iff₀ hP, one_div]
  have hxlt : x < K⁻¹ * P := by
    have hm := mul_lt_mul_of_pos_left h (inv_pos.mpr hK)
    rwa [← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul] at hm
  exact le_of_lt hxlt

/-- **The result: an explicit bound holds frequently.**
For a prime `p`, a real `α` and `k : ℕ`, if the valuation-power inequality of the reduction's `H2`,
instantiated at `k+1`, holds for arbitrarily large `n` — that is, for every `N` there is `n ≥ N` with
`(k+1) * (n * ‖n α‖) < p ^ padicValNat p n` — then

  `n * ‖n‖_p * ‖n α‖ ≤ 1 / (k+1)` for arbitrarily large `n`.

This is the file's mathematical content: the valuation gain `p ^ v_p n` in the hypothesis is spent to
convert archimedean smallness `n ‖n α‖` into an explicit upper bound on the sequence whose `liminf` is
the target. The chain is `n ‖n‖_p ‖n α‖ = (n ‖n α‖) / p ^ v_p n < 1/(k+1)`, with `padicNorm` rewritten
by `padicNorm_eq_inv_pow` and the division comparison closed by `div_le_one_div_of_mul_lt`. -/
lemma frequently_le_inv_succ {α : ℝ} {p : ℕ} (hp : p.Prime) {k : ℕ}
    (hkey : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (((k + 1 : ℕ)) : ℝ) * ((n : ℝ) * distToNearestInt (n * α)) <
        (p : ℝ) ^ padicValNat p n) :
    ∃ᶠ n : ℕ in atTop,
      (n : ℝ) * (padicNorm p n : ℝ) * distToNearestInt (n * α) ≤ 1 / ((k : ℝ) + 1) := by
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hnN, hnk⟩ := hkey N
  refine ⟨n, hnN, ?_⟩
  by_cases hn : n = 0
  · have hz : (n : ℝ) * (padicNorm p n : ℝ) * distToNearestInt (n * α) = 0 := by
      subst hn
      simp
    rw [hz]
    have hK : (0 : ℝ) < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_pos k
    exact le_of_lt (one_div_pos.mpr hK)
  · have hpv : (0 : ℝ) < (p : ℝ) ^ padicValNat p n := pow_pos hppos _
    have hpad := padicNorm_eq_inv_pow p n hn
    have hd : (0 : ℝ) ≤ distToNearestInt ((n : ℝ) * α) := distToNearestInt_nonneg _
    have hKpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcast : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hnk
    rw [hpad]
    have heq : (n : ℝ) * ((p : ℝ) ^ padicValNat p n)⁻¹ * distToNearestInt ((n : ℝ) * α)
        = ((n : ℝ) * distToNearestInt ((n : ℝ) * α)) / ((p : ℝ) ^ padicValNat p n) := by
      rw [div_eq_mul_inv]
      ring
    rw [heq]
    exact div_le_one_div_of_mul_lt hKpos hpv hnk

end OMA.PadicLittlewoodStep

open OMA.PadicLittlewoodStep in
theorem OMA.solution :
    OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1.H1 := by
  intro hth α p hp hbad
  obtain ⟨ε, hεpos, hε⟩ := hbad
  obtain ⟨m, N₀, hm1, hb⟩ := exists_threshold hεpos hε
  have hkey := hth α p hp ⟨m, N₀, hm1, hb⟩
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  -- The content: the explicit bound, frequently (top-level `frequently_le_inv_succ`).
  have hsmall : ∀ k : ℕ, ∃ᶠ n : ℕ in atTop,
      (n : ℝ) * (padicNorm p n : ℝ) * distToNearestInt (n * α) ≤ 1 / ((k : ℝ) + 1) :=
    fun k => frequently_le_inv_succ hp (fun N => hkey (k + 1) N (by omega))
  -- Liminf bound from below by 0.
  have hu_nonneg : ∀ n : ℕ,
      (0 : ℝ) ≤ (n : ℝ) * (padicNorm p n : ℝ) * distToNearestInt (n * α) := by
    intro n
    have h1 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (padicNorm p n : ℝ) := by
      exact_mod_cast padicNorm.nonneg (p := p) (n : ℚ)
    have h3 : (0 : ℝ) ≤ distToNearestInt ((n : ℝ) * α) := distToNearestInt_nonneg _
    exact mul_nonneg (mul_nonneg h1 h2) h3
  -- Coboundedness under `≥`, proved from the frequent small values (`b = 0`).
  have hcob : atTop.IsCoboundedUnder (· ≥ ·)
      (fun n : ℕ => (n : ℝ) * (padicNorm p n : ℝ) * distToNearestInt (n * α)) := by
    refine ⟨0, ?_⟩
    intro a ha
    rw [Filter.eventually_map] at ha
    by_contra hneg
    push Not at hneg
    have h1a : (0 : ℝ) < 1 / a := one_div_pos.mpr hneg
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / a)
    have hkpos : (0 : ℝ) < (k : ℝ) := lt_trans h1a hk
    have hka : 1 / (k : ℝ) < a := by
      rw [div_lt_iff₀ hkpos]
      have h1 : (1 : ℝ) < (k : ℝ) * a := (div_lt_iff₀ hneg).mp hk
      linarith
    have hmono : 1 / ((k : ℝ) + 1) ≤ 1 / (k : ℝ) :=
      one_div_le_one_div_of_le hkpos (by linarith)
    have hfreq := (hsmall k).mono
      (fun n hn => lt_of_le_of_lt hn (lt_of_le_of_lt hmono hka))
    have ha' : ∀ᶠ n : ℕ in atTop,
        ¬ ((n : ℝ) * (padicNorm p n : ℝ) * distToNearestInt (n * α) < a) :=
      ha.mono (fun n hn => not_lt.mpr hn)
    exact hfreq ha'
  -- `liminf ≤ 0`.
  have hle : atTop.liminf
      (fun n : ℕ => (n : ℝ) * (padicNorm p n : ℝ) * distToNearestInt (n * α)) ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    have h1δ : (0 : ℝ) < 1 / δ := one_div_pos.mpr hδ
    have hkpos : (0 : ℝ) < (k : ℝ) := lt_trans h1δ hk
    have hkδ : 1 / (k : ℝ) < δ := by
      rw [div_lt_iff₀ hkpos]
      have h1 : (1 : ℝ) < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
      linarith
    have hmono : 1 / ((k : ℝ) + 1) ≤ 1 / (k : ℝ) :=
      one_div_le_one_div_of_le hkpos (by linarith)
    have hu_bdd : atTop.IsBoundedUnder (· ≥ ·)
        (fun n : ℕ => (n : ℝ) * (padicNorm p n : ℝ) * distToNearestInt (n * α)) :=
      ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall hu_nonneg)⟩
    have hlim := Filter.liminf_le_of_frequently_le (f := atTop)
      (u := fun n : ℕ => (n : ℝ) * (padicNorm p n : ℝ) * distToNearestInt (n * α))
      (a := 1 / ((k : ℝ) + 1)) (hsmall k) hu_bdd
    linarith
  -- `0 ≤ liminf`.
  have hge : (0 : ℝ) ≤ atTop.liminf
      (fun n : ℕ => (n : ℝ) * (padicNorm p n : ℝ) * distToNearestInt (n * α)) :=
    Filter.le_liminf_of_le hcob (Filter.Eventually.of_forall hu_nonneg)
  exact le_antisymm hle hge
