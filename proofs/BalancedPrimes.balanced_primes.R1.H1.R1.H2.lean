import OMAReductions.R_BalancedPrimes_balanced_primes_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Balanced primes — step `BalancedPrimes.balanced_primes.R1.H1.R1.H2`

Proof of `OMA.R_BalancedPrimes_balanced_primes_R1_H1_R1.H2`, the *unconditional prime-power error
term* of the merged reduction `R_BalancedPrimes_balanced_primes_R1_H1_R1` (@galkatz373):

  ∃ K, ∀ k ≥ K, (k : ℝ) * ∑_{p ∈ Ico (2^k) (2^(k+1)), p % 30 ∈ {1,7,11,17}, ¬(p,p+6,p+12 all prime)}
      Λ p * Λ (p+6) * Λ (p+12) ≤ 2^k

Why it is true (and why no sieve is needed).  `Λ` vanishes off prime powers, so a summand is
non-zero only when `p`, `p+6` and `p+12` are all prime powers; the filter `¬ (all three prime)`
then forces one of the three to be a *proper* prime power `q^a`, `a ≥ 2`.  For a fixed offset
`j ∈ {0,6,12}` the value `p + j` determines `p`, so the contributing `p` inject into the proper
prime powers below `2^(k+4)`, of which there are at most `(k+5) · 2^(k/2+3)`.  Each term is at
most `k^3`, since `Λ m ≤ log m < 0.7 (k+2)` for `m < 2^(k+2)`.  Hence
`k · sum ≤ 3·8·k^4 (k+5) · 2^(k/2)`, and `(96 k^4 (k+5))^2 ≤ 2^k` for `k ≥ 128`.

The middle offset is genuinely needed: `p = 337` has `p + 6 = 7^3`, so a count using only the
offsets `0` and `12` would miss live terms.

Credit.  The reduction `R_BalancedPrimes_balanced_primes_R1_H1_R1` is @galkatz373's, and this
file proves its hypothesis `H2` (the second of the reduction's two hypotheses; `main : H1 -> H2 -> R1.H1`),
which is the unconditional prime-power error term.  Both named
lemmas below (the dyadic counting bound and the closing arithmetic `(96 k^4 (k+5))^2 ≤ 2^k` for
`k ≥ 128`) are proved here from scratch by `Nat`/`Finset` induction: no sieve, no prime number
theorem, and no unproved input beyond Mathlib's von Mangoldt API.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction



/-!
# A closing arithmetic inequality

For `k ≥ 128`, `(96 * k^4 * (k+5))^2 ≤ 2^k`.

The proof is a single induction on `k`, starting at `128`.  The inductive step is
reduced to the product inequality

  `(k+1)^8 * (k+6)^2 ≤ 2 * k^8 * (k+5)^2`,

which in turn follows by cross-multiplying the two linear bounds
`128 * (k+1) ≤ 129 * k` and `133 * (k+6) ≤ 134 * (k+5)` (both equivalent to `128 ≤ k`)
and using the numerical fact `129^8 * 134^2 ≤ 2 * 128^8 * 133^2`.

No `sorry`, no `axiom`, no `native_decide`; the only arithmetic automation used is
`norm_num` (on closed numerals), `nlinarith` (on linear goals) and `ring`.
-/

namespace ArithKey

/-- Cross-multiplied ratio bound for the induction step. -/
lemma step_prod (n : ℕ) (hn : 128 ≤ n) :
    (n + 1) ^ 8 * (n + 6) ^ 2 ≤ 2 * n ^ 8 * (n + 5) ^ 2 := by
  have h1 : 128 * (n + 1) ≤ 129 * n := by omega
  have h2 : 133 * (n + 6) ≤ 134 * (n + 5) := by omega
  have hp : (128 * (n + 1)) ^ 8 ≤ (129 * n) ^ 8 := Nat.pow_le_pow_left h1 8
  have hq : (133 * (n + 6)) ^ 2 ≤ (134 * (n + 5)) ^ 2 := Nat.pow_le_pow_left h2 2
  have hpq : (128 * (n + 1)) ^ 8 * (133 * (n + 6)) ^ 2 ≤
      (129 * n) ^ 8 * (134 * (n + 5)) ^ 2 := Nat.mul_le_mul hp hq
  have hconst : 129 ^ 8 * 134 ^ 2 ≤ 2 * (128 ^ 8 * 133 ^ 2) := by norm_num
  have e1 : (128 * (n + 1)) ^ 8 * (133 * (n + 6)) ^ 2 =
      (128 ^ 8 * 133 ^ 2) * ((n + 1) ^ 8 * (n + 6) ^ 2) := by
    rw [Nat.mul_pow, Nat.mul_pow]
    ring
  have e2 : (129 * n) ^ 8 * (134 * (n + 5)) ^ 2 =
      (129 ^ 8 * 134 ^ 2) * (n ^ 8 * (n + 5) ^ 2) := by
    rw [Nat.mul_pow, Nat.mul_pow]
    ring
  rw [e1, e2] at hpq
  have hQ : (129 ^ 8 * 134 ^ 2) * (n ^ 8 * (n + 5) ^ 2) ≤
      (2 * (128 ^ 8 * 133 ^ 2)) * (n ^ 8 * (n + 5) ^ 2) :=
    Nat.mul_le_mul_right (n ^ 8 * (n + 5) ^ 2) hconst
  have hfinal : (128 ^ 8 * 133 ^ 2) * ((n + 1) ^ 8 * (n + 6) ^ 2) ≤
      (128 ^ 8 * 133 ^ 2) * (2 * n ^ 8 * (n + 5) ^ 2) := by
    calc
      (128 ^ 8 * 133 ^ 2) * ((n + 1) ^ 8 * (n + 6) ^ 2)
          ≤ (129 ^ 8 * 134 ^ 2) * (n ^ 8 * (n + 5) ^ 2) := hpq
      _ ≤ (2 * (128 ^ 8 * 133 ^ 2)) * (n ^ 8 * (n + 5) ^ 2) := hQ
      _ = (128 ^ 8 * 133 ^ 2) * (2 * n ^ 8 * (n + 5) ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left hfinal (by positivity)

/-- The closing arithmetic lemma. -/
theorem key_arith : ∀ k : ℕ, 128 ≤ k → (96 * k ^ 4 * (k + 5)) ^ 2 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hprod : (n + 1) ^ 8 * (n + 6) ^ 2 ≤ 2 * n ^ 8 * (n + 5) ^ 2 :=
      step_prod n hn
    have hstep : (96 * (n + 1) ^ 4 * (n + 6)) ^ 2 ≤
        2 * (96 * n ^ 4 * (n + 5)) ^ 2 := by
      calc
        (96 * (n + 1) ^ 4 * (n + 6)) ^ 2
            = 96 ^ 2 * ((n + 1) ^ 8 * (n + 6) ^ 2) := by ring
        _ ≤ 96 ^ 2 * (2 * n ^ 8 * (n + 5) ^ 2) := Nat.mul_le_mul_left _ hprod
        _ = 2 * (96 * n ^ 4 * (n + 5)) ^ 2 := by ring
    calc
      (96 * (n + 1) ^ 4 * (n + 1 + 5)) ^ 2
          = (96 * (n + 1) ^ 4 * (n + 6)) ^ 2 := by ring
      _ ≤ 2 * (96 * n ^ 4 * (n + 5)) ^ 2 := hstep
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by
        rw [pow_succ]
        ring

end ArithKey

namespace BalPrimesErr

/-! ## 2. von Mangoldt API and the term bound -/

/-- `Λ n ≠ 0` gives a prime power presentation `n = q ^ a` with `a ≥ 1`. -/
theorem vm_prime_pow_of_ne_zero {n : ℕ} (h : ArithmeticFunction.vonMangoldt n ≠ 0) :
    ∃ q a : ℕ, q.Prime ∧ 1 ≤ a ∧ n = q ^ a := by
  have hpp : IsPrimePow n := (ArithmeticFunction.vonMangoldt_ne_zero_iff (n := n)).mp h
  obtain ⟨q, a, hq, ha, hpow⟩ := (isPrimePow_nat_iff n).mp hpp
  exact ⟨q, a, hq, by omega, hpow.symm⟩

/-- A prime power `q ^ a`, `a ≥ 1`, that is not itself prime has `a ≥ 2`. -/
theorem vm_prime_pow_exp_ge_two {q a : ℕ} (hq : q.Prime) (ha : 1 ≤ a)
    (hnot : ¬ (q ^ a).Prime) : 2 ≤ a := by
  have ha_ne_one : a ≠ 1 := by
    intro h
    apply hnot
    rw [h, pow_one]
    exact hq
  omega

/-- **Term bound.**  `Λ m ≤ (7/10)(k+2)` when `k ≥ 10`, `1 ≤ m < 2^(k+2)`. -/
theorem term_bound {k m : ℕ} (hk : 10 ≤ k) (hm1 : 1 ≤ m) (hm : m < 2 ^ (k + 2)) :
    ArithmeticFunction.vonMangoldt m ≤ ((7 : ℝ) / 10) * ((k : ℝ) + 2) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hmR : (m : ℝ) < ((2 : ℕ) ^ (k + 2) : ℝ) := by exact_mod_cast hm
  have h2 : ((2 : ℕ) ^ (k + 2) : ℝ) = (2 : ℝ) ^ (k + 2) := by push_cast; ring
  rw [h2] at hmR
  have hloglt : Real.log (m : ℝ) < Real.log ((2 : ℝ) ^ (k + 2)) := Real.log_lt_log hmpos hmR
  have hlogpow : Real.log ((2 : ℝ) ^ (k + 2)) = ((k : ℝ) + 2) * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  rw [hlogpow] at hloglt
  have hlog2 : Real.log 2 < (7 : ℝ) / 10 := by linarith [Real.log_two_lt_d9]
  have hfinal : Real.log (m : ℝ) < ((7 : ℝ) / 10) * ((k : ℝ) + 2) := by
    calc Real.log (m : ℝ) < ((k : ℝ) + 2) * Real.log 2 := hloglt
      _ < ((k : ℝ) + 2) * ((7 : ℝ) / 10) := mul_lt_mul_of_pos_left hlog2 (by positivity)
      _ = ((7 : ℝ) / 10) * ((k : ℝ) + 2) := by ring
  exact (ArithmeticFunction.vonMangoldt_le_log (n := m)).trans hfinal.le

/-- **Triple bound.**  `Λ p · Λ (p+6) · Λ (p+12) ≤ k^3` for `k ≥ 10`, `p ≥ 2`, `p + 12 < 2^(k+2)`. -/
theorem triple_bound {k p : ℕ} (hk : 10 ≤ k) (hp : 2 ≤ p) (hplt : p + 12 < 2 ^ (k + 2)) :
    ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (p + 6)
        * ArithmeticFunction.vonMangoldt (p + 12) ≤ (k : ℝ) ^ 3 := by
  set t : ℝ := ((7 : ℝ) / 10) * ((k : ℝ) + 2) with ht
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have h1 : ArithmeticFunction.vonMangoldt p ≤ t := by rw [ht]; exact term_bound hk (by omega) (by omega)
  have h2 : ArithmeticFunction.vonMangoldt (p + 6) ≤ t := by rw [ht]; exact term_bound hk (by omega) (by omega)
  have h3 : ArithmeticFunction.vonMangoldt (p + 12) ≤ t := by rw [ht]; exact term_bound hk (by omega) (by omega)
  have h23 : ArithmeticFunction.vonMangoldt (p + 6) * ArithmeticFunction.vonMangoldt (p + 12) ≤ t * t := by
    calc ArithmeticFunction.vonMangoldt (p + 6) * ArithmeticFunction.vonMangoldt (p + 12)
        ≤ t * ArithmeticFunction.vonMangoldt (p + 12) :=
          mul_le_mul_of_nonneg_right h2 (ArithmeticFunction.vonMangoldt_nonneg (n := p + 12))
      _ ≤ t * t := mul_le_mul_of_nonneg_left h3 ht0
  have hprod : ArithmeticFunction.vonMangoldt p
        * (ArithmeticFunction.vonMangoldt (p + 6) * ArithmeticFunction.vonMangoldt (p + 12)) ≤ t * (t * t) := by
    calc ArithmeticFunction.vonMangoldt p
          * (ArithmeticFunction.vonMangoldt (p + 6) * ArithmeticFunction.vonMangoldt (p + 12))
        ≤ t * (ArithmeticFunction.vonMangoldt (p + 6) * ArithmeticFunction.vonMangoldt (p + 12)) :=
          mul_le_mul_of_nonneg_right h1
            (mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := p + 6))
              (ArithmeticFunction.vonMangoldt_nonneg (n := p + 12)))
      _ ≤ t * (t * t) := mul_le_mul_of_nonneg_left h23 ht0
  have htle : t ≤ (k : ℝ) := by
    rw [ht]
    have hkR : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have ht3 : t ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ ht0 htle 3
  calc ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (p + 6)
        * ArithmeticFunction.vonMangoldt (p + 12)
      = ArithmeticFunction.vonMangoldt p
          * (ArithmeticFunction.vonMangoldt (p + 6) * ArithmeticFunction.vonMangoldt (p + 12)) := by ring
    _ ≤ t * (t * t) := hprod
    _ = t ^ 3 := by ring
    _ ≤ (k : ℝ) ^ 3 := ht3



/-
# Counting proper prime powers (`PPCount`)

Mathlib-only: no proof holes, no new
axioms, no kernel-bypassing tactics -- every statement below is fully proved.

Two statements, both about the set of *proper prime powers* up to `Y`
(numbers with a representation `q ^ a`, `a ≥ 2`; the degenerate `0 = 0 ^ 2` and `1 = 1 ^ 2`
are included, which only makes the set larger and the bounds stronger):

* `PP_card_le`   : `#(PP (2 ^ (k + 4))) ≤ (k + 5) * 2 ^ (k / 2 + 3)`;
* `card_bound'`  : the dyadic-band set of `p` for which `p, p+6, p+12` are all prime powers but
  not all prime has cardinality `≤ 3 * ((k + 5) * 2 ^ (k / 2 + 3))` for `k ≥ 4`;
* `card_bound`   : the same with the extra residue condition `p % 30 ∈ {1,7,11,17}`.

The counting is elementary: every `m = q ^ a ≤ Y` with `a ≥ 2` has `q ≤ √Y` and (for a non-degenerate
`q ≥ 2`) `a ≤ log₂ Y`; hence `PP Y` is covered by the `k+5` sets `{q^a : q ≤ √Y}`, `a = 0..k+4`.
For the dyadic set, "not all prime" picks one of the three positions at which the prime power is
proper, and `p ↦ p + j` injects that piece into `PP (2^(k+4))`, so three copies suffice.
-/



open Finset
open Classical

end BalPrimesErr

namespace PPCount

/-- Proper prime powers up to `Y`: numbers of the shape `q ^ a` with `a ≥ 2` (bounded above by `Y`). -/
noncomputable def PP (Y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (Y + 1)).filter (fun m => ∃ q a : ℕ, 2 ≤ a ∧ q ^ a = m)

lemma mem_PP {Y m : ℕ} :
    m ∈ PP Y ↔ m ≤ Y ∧ ∃ q a : ℕ, 2 ≤ a ∧ q ^ a = m := by
  simp only [PP, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- The `j`-th piece of a set: members of `P` whose `j`-th translate is a proper prime power. -/
noncomputable def PPSet (P : Finset ℕ) (j : ℕ) : Finset ℕ := by
  classical
  exact P.filter (fun p => ∃ q a : ℕ, 2 ≤ a ∧ 2 ≤ q ∧ q ^ a = p + j)

lemma mem_PPSet {P : Finset ℕ} {j p : ℕ} :
    p ∈ PPSet P j ↔ p ∈ P ∧ ∃ q a : ℕ, 2 ≤ a ∧ 2 ≤ q ∧ q ^ a = p + j := by
  simp only [PPSet, Finset.mem_filter]

/-- **Counting proper prime powers.**  `#(PP (2^(k+4))) ≤ (k+5) * 2^(k/2+3)`. -/
theorem PP_card_le (k : ℕ) :
    (PP (2 ^ (k + 4))).card ≤ (k + 5) * 2 ^ (k / 2 + 3) := by
  classical
  set Y : ℕ := 2 ^ (k + 4) with hY
  have hY1 : 1 ≤ Y := by
    rw [hY]
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))
  -- (i) strict square-root bound:  `√Y < 2^(k/2+3)`.
  have hsqrt_lt : Nat.sqrt Y < 2 ^ (k / 2 + 3) := by
    rw [Nat.sqrt_lt']
    rw [hY, ← pow_mul]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  -- (ii) covering by the `k+5` sets `{q^a : q ≤ √Y}`.
  have hcover : PP Y ⊆ (Finset.range (k + 5)).biUnion
      (fun a => (Finset.range (Nat.sqrt Y + 1)).image (fun q => q ^ a)) := by
    intro m hm
    rw [mem_PP] at hm
    obtain ⟨hmY, q, a, ha2, hqa⟩ := hm
    rw [Finset.mem_biUnion]
    by_cases hq : 2 ≤ q
    · -- non-degenerate base: keep the exponent `a`
      refine ⟨a, Finset.mem_range.mpr ?_, Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr ?_, hqa⟩⟩
      · -- `a ≤ k+4` from `2^a ≤ q^a = m ≤ Y = 2^(k+4)`
        have h2a : 2 ^ a ≤ 2 ^ (k + 4) := by
          calc 2 ^ a ≤ q ^ a := Nat.pow_le_pow_left hq a
            _ = m := hqa
            _ ≤ Y := hmY
            _ = 2 ^ (k + 4) := hY
        have := (Nat.pow_le_pow_iff_right (a := 2) (by norm_num : 1 < 2)).mp h2a
        omega
      · -- `q ≤ √Y` from `q^2 ≤ q^a = m ≤ Y`
        have hq2 : q ^ 2 ≤ Y := by
          calc q ^ 2 ≤ q ^ a := Nat.pow_le_pow_right (by omega : 0 < q) ha2
            _ = m := hqa
            _ ≤ Y := hmY
        have := (Nat.le_sqrt' (m := q) (n := Y)).mpr hq2
        omega
    · -- degenerate base `q ≤ 1`: replace the exponent by `2`
      have hq01 : q = 0 ∨ q = 1 := by omega
      have hqY : q ^ 2 ≤ Y := by
        rcases hq01 with rfl | rfl <;> simp [hY1]
      refine ⟨2, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr ?_, ?_⟩⟩
      · exact Nat.lt_succ_of_le ((Nat.le_sqrt' (m := q) (n := Y)).mpr hqY)
      · rcases hq01 with rfl | rfl
        · rw [← hqa, Nat.zero_pow (by norm_num : 0 < 2), Nat.zero_pow (by omega : 0 < a)]
        · rw [← hqa]; simp
  -- (iii) cardinality chain
  calc (PP Y).card
      ≤ ((Finset.range (k + 5)).biUnion
          (fun a => (Finset.range (Nat.sqrt Y + 1)).image (fun q => q ^ a))).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ a ∈ Finset.range (k + 5),
          ((Finset.range (Nat.sqrt Y + 1)).image (fun q => q ^ a)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ Finset.range (k + 5), (Finset.range (Nat.sqrt Y + 1)).card :=
        Finset.sum_le_sum (fun a _ => Finset.card_image_le)
    _ = (k + 5) * (Nat.sqrt Y + 1) := by
        rw [Finset.sum_const, Finset.card_range, Finset.card_range, smul_eq_mul]
    _ ≤ (k + 5) * 2 ^ (k / 2 + 3) :=
        Nat.mul_le_mul_left _ (by omega)

/-- **Dyadic-band counting bound, residue-free (stronger) form.**  For `k ≥ 4`, the set of `p` in
`[2^k, 2^(k+1))` such that `p, p+6, p+12` all carry non-zero von Mangoldt weight but are *not* all
prime has at most `3 * ((k+5) * 2^(k/2+3))` elements. -/
theorem card_bound' (k : ℕ) (hk : 4 ≤ k) :
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun p =>
        ¬ (Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12)) ∧
        ArithmeticFunction.vonMangoldt p ≠ 0 ∧ ArithmeticFunction.vonMangoldt (p + 6) ≠ 0 ∧
        ArithmeticFunction.vonMangoldt (p + 12) ≠ 0)).card
      ≤ 3 * ((k + 5) * (2 ^ (k / 2 + 3))) := by
  classical
  -- the stronger, residue-free version of the set
  set P : Finset ℕ := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun p =>
      ¬ (Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12)) ∧
      ArithmeticFunction.vonMangoldt p ≠ 0 ∧ ArithmeticFunction.vonMangoldt (p + 6) ≠ 0 ∧
      ArithmeticFunction.vonMangoldt (p + 12) ≠ 0) with hP
  -- every element is a prime power triple
  have hdata : ∀ p ∈ P, 2 ^ k ≤ p ∧ p < 2 ^ (k + 1) ∧ IsPrimePow p ∧ IsPrimePow (p + 6) ∧
      IsPrimePow (p + 12) ∧ ¬ (Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12)) := by
    intro p hp
    rw [hP, Finset.mem_filter, Finset.mem_Ico] at hp
    obtain ⟨⟨h1, h2⟩, hnp, h0, h6, h12⟩ := hp
    exact ⟨h1, h2, ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h0,
      ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h6,
      ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h12, hnp⟩
  -- a prime power that is not prime is a *proper* prime power (with `2 ≤ q`, `2 ≤ a`)
  have hproper : ∀ n : ℕ, IsPrimePow n → ¬ Nat.Prime n →
      ∃ q a : ℕ, 2 ≤ a ∧ 2 ≤ q ∧ q ^ a = n := by
    intro n hn hnpn
    obtain ⟨q, a, hq, ha0, hqa⟩ := (isPrimePow_def (R := ℕ) n).mp hn
    have hq' : Nat.Prime q := Nat.prime_iff.mpr hq
    have ha2 : 2 ≤ a := by
      rcases Nat.lt_or_ge a 2 with h | h
      · interval_cases a
        rw [pow_one] at hqa
        exact absurd (hqa ▸ hq') hnpn
      · exact h
    exact ⟨q, a, ha2, hq'.two_le, hqa⟩
  -- the dyadic window fits inside `2^(k+4)`
  have hbig : 2 ^ (k + 1) + 12 ≤ 2 ^ (k + 4) := by
    have h8 : 2 ^ (k + 4) = 2 ^ (k + 1) * 8 := by
      rw [show k + 4 = k + 1 + 3 by omega, pow_add]
      norm_num
    have h32 : 32 ≤ 2 ^ (k + 1) := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h12 : 12 ≤ 2 ^ (k + 1) * 7 :=
      le_trans (by norm_num) (Nat.mul_le_mul_right 7 h32)
    omega
  -- (1) covering by three translated copies of `PP (2^(k+4))`
  have hcover : P ⊆ ({0, 6, 12} : Finset ℕ).biUnion (PPSet P) := by
    intro p hp
    obtain ⟨h1, h2, hp0, hp6, hp12, hnp⟩ := hdata p hp
    have hmem : p ∈ PPSet P 0 ∨ p ∈ PPSet P 6 ∨ p ∈ PPSet P 12 := by
      by_cases hp' : Nat.Prime p
      · by_cases hp6' : Nat.Prime (p + 6)
        · have hp12' : ¬ Nat.Prime (p + 12) := fun h => hnp ⟨hp', hp6', h⟩
          exact Or.inr (Or.inr (mem_PPSet.mpr ⟨hp, hproper _ hp12 hp12'⟩))
        · exact Or.inr (Or.inl (mem_PPSet.mpr ⟨hp, hproper _ hp6 hp6'⟩))
      · exact Or.inl (mem_PPSet.mpr ⟨hp, hproper _ hp0 hp'⟩)
    rw [Finset.mem_biUnion]
    rcases hmem with h | h | h
    · exact ⟨0, by simp, h⟩
    · exact ⟨6, by simp, h⟩
    · exact ⟨12, by simp, h⟩
  -- (2) each translated piece injects into `PP (2^(k+4))` via `p ↦ p + j`
  have hpiece : ∀ j ∈ ({0, 6, 12} : Finset ℕ), (PPSet P j).card ≤ (PP (2 ^ (k + 4))).card := by
    intro j hj
    have hj' : j = 0 ∨ j = 6 ∨ j = 12 := by simpa using hj
    have hsub : (PPSet P j).image (fun p => p + j) ⊆ PP (2 ^ (k + 4)) := by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hpP, q, a, ha2, hq2, hqa⟩ := mem_PPSet.mp hp
      obtain ⟨h1, h2, _, _, _, _⟩ := hdata p hpP
      rw [mem_PP]
      refine ⟨?_, q, a, ha2, hqa⟩
      rcases hj' with rfl | rfl | rfl <;> omega
    have hinj : Set.InjOn (fun p : ℕ => p + j) ↑(PPSet P j) := by
      intro a _ b _ hab
      simp only at hab
      omega
    have himgcard : ((PPSet P j).image (fun p => p + j)).card = (PPSet P j).card :=
      Finset.card_image_of_injOn hinj
    calc (PPSet P j).card = ((PPSet P j).image (fun p => p + j)).card := himgcard.symm
      _ ≤ (PP (2 ^ (k + 4))).card := Finset.card_le_card hsub
  -- (3) cardinality chain
  have hPbound : P.card ≤ 3 * ((k + 5) * 2 ^ (k / 2 + 3)) := by
    calc P.card ≤ (({0, 6, 12} : Finset ℕ).biUnion (PPSet P)).card := Finset.card_le_card hcover
      _ ≤ ∑ j ∈ ({0, 6, 12} : Finset ℕ), (PPSet P j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ ({0, 6, 12} : Finset ℕ), (PP (2 ^ (k + 4))).card :=
          Finset.sum_le_sum hpiece
      _ = 3 * (PP (2 ^ (k + 4))).card := by
          rw [Finset.sum_const, smul_eq_mul]
          norm_num
      _ ≤ 3 * ((k + 5) * 2 ^ (k / 2 + 3)) := Nat.mul_le_mul_left 3 (PP_card_le k)
  exact hPbound

/-- **Dyadic-band counting bound**: the additional restriction
`p % 30 ∈ {1,7,11,17}` can only shrink the set, so it follows from `card_bound'`. -/
theorem card_bound (k : ℕ) (hk : 4 ≤ k) :
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun p =>
        (p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 17) ∧
        ¬ (Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12)) ∧
        ArithmeticFunction.vonMangoldt p ≠ 0 ∧ ArithmeticFunction.vonMangoldt (p + 6) ≠ 0 ∧
        ArithmeticFunction.vonMangoldt (p + 12) ≠ 0)).card
      ≤ 3 * ((k + 5) * (2 ^ (k / 2 + 3))) := by
  classical
  refine le_trans ?_ (card_bound' k hk)
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter] at hp
  exact Finset.mem_filter.mpr ⟨hp.1, hp.2.2⟩

end PPCount



/-!
# Assembly of the step `BalancedPrimes.balanced_primes.R1.H1.R1.H2`

(the unconditional prime-power error term of the merged Hardy--Littlewood
mod-30 3-tuple correlation reduction, credit @galkatz373).

The whole step is reduced here to three NAMED hypotheses:

  IngA  (term bound)   : `Λ p * Λ (p+6) * Λ (p+12) ≤ k^3` on the window.
  IngB  (card bound)   : the support of the summand (`Λ ≠ 0` on all three shifts)
                         has at most `3 * ((k+5) * 2^(k/2+3))` elements.
  IngC  (arithmetic)   : `96 * k^4 * (k+5) ≤ 2^(k/2)` for `k ≥ 128`.

`step_of_ingredients` proves the step from them with `K = 128`, with no `sorry`
and no gap; `H2_eq` checks by `rfl` that the statement proved is exactly the
step of the merged reduction: it reduces the step to three named ingredients (the term bound, the
dyadic counting bound, and the closing arithmetic), each of which is proved above, and it fixes
`K = 128`.  Fidelity of the statement is checked by the kernel via `H2_eq : H2 = … := rfl`.
-/

namespace BalAssembly

open Finset

/-- The dyadic window `Ico (2^k) (2^(k+1))`. -/
def win (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))

/-- The summand `Λ p * Λ (p + 6) * Λ (p + 12)`. -/
noncomputable def F (p : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (p + 6) *
    ArithmeticFunction.vonMangoldt (p + 12)

/-- The `Bad` index set of the error term: the four admissible residues mod 30
minus the genuine prime triples. -/
def Bad (k : ℕ) : Finset ℕ :=
  (win k).filter (fun p =>
    (p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 17) ∧
      ¬ (Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12)))

/-- The support of the summand: all three von Mangoldt weights are non-zero
(equivalently, all three of `p`, `p + 6`, `p + 12` are prime powers). -/
noncomputable def supp (k : ℕ) : Finset ℕ := by
  classical
  exact (win k).filter (fun p =>
    ArithmeticFunction.vonMangoldt p ≠ 0 ∧ ArithmeticFunction.vonMangoldt (p + 6) ≠ 0 ∧
      ArithmeticFunction.vonMangoldt (p + 12) ≠ 0)

/-- The step, stated verbatim as `OMA.R_BalancedPrimes_balanced_primes_R1_H1_R1.H2`
in `reductions/BalancedPrimes.balanced_primes.R1.H1.R1.lean` (lines 88-98). -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    (k : ℝ) *
      ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun p => (p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 17) ∧
            ¬ (Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12))),
        ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (p + 6) *
          ArithmeticFunction.vonMangoldt (p + 12) ≤ (2 ^ k : ℝ)

/-- Ingredient A (term bound): `Λ p * Λ (p+6) * Λ (p+12) ≤ k^3` for `p + 12 < 2^(k+2)`. -/
def IngA : Prop :=
  ∀ k p : ℕ, 10 ≤ k → 2 ≤ p → p + 12 < 2 ^ (k + 2) →
    ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (p + 6) *
      ArithmeticFunction.vonMangoldt (p + 12) ≤ (k : ℝ) ^ 3

/-- Ingredient B (card bound): the support in the window has at most
`3 * ((k+5) * 2^(k/2+3))` elements.  Note: no `% 30` restriction — the
admissible part is bounded by `Finset.card_le_card`. -/
noncomputable def badSupp (k : ℕ) : Finset ℕ := by
  classical
  exact (win k).filter (fun p =>
    ¬ (Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12)) ∧
      ArithmeticFunction.vonMangoldt p ≠ 0 ∧ ArithmeticFunction.vonMangoldt (p + 6) ≠ 0 ∧
        ArithmeticFunction.vonMangoldt (p + 12) ≠ 0)

def IngB : Prop :=
  ∀ k : ℕ, 4 ≤ k → (badSupp k).card ≤ 3 * ((k + 5) * 2 ^ (k / 2 + 3))

/-- Ingredient C (arithmetic), in the real `rpow` form actually used below:
`96 * k^4 * (k+5) ≤ 2^(k/2)` for `k ≥ 128`. -/
def IngC : Prop :=
  ∀ k : ℕ, 128 ≤ k → 96 * (k : ℝ) ^ 4 * ((k : ℝ) + 5) ≤ (2 : ℝ) ^ ((k : ℝ) / 2)

/-- **Fidelity of the statement.**  The copy `H2` above is *definitionally equal*
to the real step `OMA.R_BalancedPrimes_balanced_primes_R1_H1_R1.H2` of the merged
reduction, so anything proved for `H2` is a proof of the step itself.  Checked by
the kernel (`rfl`), not by eye. -/
theorem H2_eq : H2 = OMA.R_BalancedPrimes_balanced_primes_R1_H1_R1.H2 := rfl

/-- The final threshold. -/
def K : ℕ := 128

/-- `√(2^k) = 2^(k/2)` in `ℝ`, the bridge needed to convert the `ℕ`-squared form of
ingredient C into the `rpow` form used in the assembly. -/
theorem sqrt_two_pow (k : ℕ) : Real.sqrt ((2 : ℝ) ^ k) = (2 : ℝ) ^ ((k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (x := (2 : ℝ)) (n := k),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  push_cast
  ring

/-- Ingredient C in the `ℕ`-squared form `(96 * k^4 * (k+5))^2 ≤ 2^k` implies the
`rpow` form `IngC` used by the assembly (any threshold `K₀` with `K₀ ≥ 128` works). -/
theorem IngC_of_nat (h : ∀ k : ℕ, 128 ≤ k → (96 * k ^ 4 * (k + 5)) ^ 2 ≤ 2 ^ k) : IngC := by
  intro k hk
  set a : ℝ := 96 * (k : ℝ) ^ 4 * ((k : ℝ) + 5) with ha
  have hk' : a ^ 2 ≤ (2 : ℝ) ^ k := by
    have h1 : ((96 * k ^ 4 * (k + 5) : ℕ) : ℝ) ^ 2 ≤ ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast h k hk
    have h2 : ((96 * k ^ 4 * (k + 5) : ℕ) : ℝ) = a := by
      simp only [ha]
      push_cast
      ring
    have h3 : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; ring
    rwa [h2, h3] at h1
  have hsqrt : a ≤ Real.sqrt ((2 : ℝ) ^ k) := Real.le_sqrt_of_sq_le hk'
  rw [sqrt_two_pow] at hsqrt
  exact hsqrt

/-- **The assembly.**  Ingredients A, B, C imply the step
`BalancedPrimes.balanced_primes.R1.H1.R1.H2` with `K = 128`. -/
theorem step_of_ingredients (hA : IngA) (hB : IngB) (hC : IngC) : H2 := by
  classical
  refine ⟨K, ?_⟩
  intro k hk
  have hK : K = 128 := rfl
  have hk4 : 4 ≤ k := by omega
  have hk10 : 10 ≤ k := by omega
  -- The surviving set: `Bad k` further restricted to non-zero summands.
  set T : Finset ℕ := (Bad k).filter (fun p =>
    ArithmeticFunction.vonMangoldt p ≠ 0 ∧ ArithmeticFunction.vonMangoldt (p + 6) ≠ 0 ∧
      ArithmeticFunction.vonMangoldt (p + 12) ≠ 0) with hT
  ------------------------------------------------------------------------------
  -- (1) Terms with a zero factor contribute nothing: `∑_{Bad} = ∑_T`.
  ------------------------------------------------------------------------------
  have hzero : ∀ p ∈ Bad k, p ∉ T → F p = 0 := by
    intro p hpBad hpT
    by_contra hne
    apply hpT
    have h := hne
    simp only [F, mul_ne_zero_iff] at h
    rw [hT, Finset.mem_filter]
    exact ⟨hpBad, h.1.1, h.1.2, h.2⟩
  have hsum_eq : ∑ p ∈ T, F p = ∑ p ∈ Bad k, F p :=
    Finset.sum_subset (Finset.filter_subset _ _) hzero
  ------------------------------------------------------------------------------
  -- (2) Pointwise term bound `≤ k^3` on `T` (ingredient A).
  ------------------------------------------------------------------------------
  have hterm : ∀ p ∈ T, F p ≤ (k : ℝ) ^ 3 := by
    intro p hpT
    simp only [hT, Bad, win, Finset.mem_filter, Finset.mem_Ico] at hpT
    obtain ⟨⟨⟨hlo, hhi⟩, _⟩, _⟩ := hpT
    have hp2 : 2 ≤ p := by
      have h1 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h1
      omega
    have h12 : 12 ≤ 2 ^ (k + 1) := by
      have h : 2 ^ 4 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h
      omega
    have hlt : p + 12 < 2 ^ (k + 2) := by
      have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
        rw [show k + 2 = (k + 1) + 1 by ring, pow_succ]
        ring
      omega
    exact hA k p hk10 hp2 hlt
  have hsum_le : ∑ p ∈ T, F p ≤ (T.card : ℝ) * (k : ℝ) ^ 3 := by
    calc ∑ p ∈ T, F p ≤ ∑ _p ∈ T, (k : ℝ) ^ 3 := Finset.sum_le_sum hterm
      _ = (T.card : ℝ) * (k : ℝ) ^ 3 := by simp [Finset.sum_const, nsmul_eq_mul]
  ------------------------------------------------------------------------------
  -- (3) Cardinality of the surviving set (ingredient B + monotonicity).
  ------------------------------------------------------------------------------
  have hTsub : T ⊆ badSupp k := by
    intro p hpT
    rw [hT, Finset.mem_filter] at hpT
    obtain ⟨hpBad, h1, h2, h3⟩ := hpT
    rw [Bad, Finset.mem_filter] at hpBad
    obtain ⟨hpWin, _, hnotall⟩ := hpBad
    rw [badSupp, Finset.mem_filter]
    exact ⟨hpWin, hnotall, h1, h2, h3⟩
  have hcard_nat : T.card ≤ 3 * ((k + 5) * 2 ^ (k / 2 + 3)) :=
    le_trans (Finset.card_le_card hTsub) (hB k hk4)
  have hcast : ((3 * ((k + 5) * 2 ^ (k / 2 + 3)) : ℕ) : ℝ)
      = 24 * ((k : ℝ) + 5) * (2 : ℝ) ^ (k / 2) := by
    push_cast
    rw [pow_add]
    norm_num
    ring
  have hmono_pow : (2 : ℝ) ^ (k / 2) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.cast_div_le)
  have hcard_real : (T.card : ℝ) ≤ 24 * ((k : ℝ) + 5) * (2 : ℝ) ^ ((k : ℝ) / 2) := by
    have h1 : (T.card : ℝ) ≤ ((3 * ((k + 5) * 2 ^ (k / 2 + 3)) : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    calc (T.card : ℝ) ≤ ((3 * ((k + 5) * 2 ^ (k / 2 + 3)) : ℕ) : ℝ) := h1
      _ = 24 * ((k : ℝ) + 5) * (2 : ℝ) ^ (k / 2) := hcast
      _ ≤ 24 * ((k : ℝ) + 5) * (2 : ℝ) ^ ((k : ℝ) / 2) := by
          have hnn : (0 : ℝ) ≤ 24 * ((k : ℝ) + 5) := by positivity
          exact mul_le_mul_of_nonneg_left hmono_pow hnn
  ------------------------------------------------------------------------------
  -- (4) `k * ∑ ≤ k^4 * card ≤ k^4 * 24 (k+5) 2^(k/2) ≤ 2^(k/2) * 2^(k/2) = 2^k`.
  ------------------------------------------------------------------------------
  have hstep1 : (k : ℝ) * ∑ p ∈ T, F p ≤ (k : ℝ) * ((T.card : ℝ) * (k : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hstep2 : (k : ℝ) * ((T.card : ℝ) * (k : ℝ) ^ 3) = (k : ℝ) ^ 4 * (T.card : ℝ) := by
    ring
  have hstep3 : (k : ℝ) ^ 4 * (T.card : ℝ)
      ≤ (k : ℝ) ^ 4 * (24 * ((k : ℝ) + 5) * (2 : ℝ) ^ ((k : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_left hcard_real (by positivity)
  have hstep4 : (k : ℝ) ^ 4 * (24 * ((k : ℝ) + 5)) ≤ 96 * (k : ℝ) ^ 4 * ((k : ℝ) + 5) := by
    have h0 : (0 : ℝ) ≤ (k : ℝ) ^ 4 * ((k : ℝ) + 5) := by positivity
    nlinarith [h0]
  have hstep5 : (96 * (k : ℝ) ^ 4 * ((k : ℝ) + 5)) * (2 : ℝ) ^ ((k : ℝ) / 2)
      ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2) := by
    have hP : (0 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by positivity
    exact mul_le_mul_of_nonneg_right (hC k hk) hP
  have hsq : (2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2) = (2 ^ k : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp : (k : ℝ) / 2 + (k : ℝ) / 2 = ((k : ℕ) : ℝ) := by ring
    rw [hexp, Real.rpow_natCast]
  have hfinal : (k : ℝ) * ∑ p ∈ T, F p
      ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2) := by
    calc (k : ℝ) * ∑ p ∈ T, F p
        ≤ (k : ℝ) * ((T.card : ℝ) * (k : ℝ) ^ 3) := hstep1
      _ = (k : ℝ) ^ 4 * (T.card : ℝ) := hstep2
      _ ≤ (k : ℝ) ^ 4 * (24 * ((k : ℝ) + 5) * (2 : ℝ) ^ ((k : ℝ) / 2)) := hstep3
      _ = ((k : ℝ) ^ 4 * (24 * ((k : ℝ) + 5))) * (2 : ℝ) ^ ((k : ℝ) / 2) := by ring
      _ ≤ (96 * (k : ℝ) ^ 4 * ((k : ℝ) + 5)) * (2 : ℝ) ^ ((k : ℝ) / 2) := by
          exact mul_le_mul_of_nonneg_right hstep4 (by positivity)
      _ ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2) := hstep5
  change (k : ℝ) * ∑ p ∈ Bad k, F p ≤ (2 ^ k : ℝ)
  calc (k : ℝ) * ∑ p ∈ Bad k, F p
      = (k : ℝ) * ∑ p ∈ T, F p := by rw [hsum_eq]
    _ ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2) := hfinal
    _ = (2 ^ k : ℝ) := hsq

/-- **The step itself**, in the exact namespace and statement of the merged
reduction `reductions/BalancedPrimes.balanced_primes.R1.H1.R1.lean`. -/
theorem step_of_ingredients_target (hA : IngA) (hB : IngB) (hC : IngC) :
    OMA.R_BalancedPrimes_balanced_primes_R1_H1_R1.H2 := by
  rw [← H2_eq]
  exact step_of_ingredients hA hB hC

end BalAssembly

/-! ## 5. The step itself -/

/-- The exact statement of `BalancedPrimes.balanced_primes.R1.H1.R1.H2`. -/
theorem OMA.solution : OMA.R_BalancedPrimes_balanced_primes_R1_H1_R1.H2 :=
  BalAssembly.step_of_ingredients_target
    (fun k p hk hp hlt => BalPrimesErr.triple_bound hk hp hlt)
    (fun k hk => PPCount.card_bound' k hk)
    (BalAssembly.IngC_of_nat ArithKey.key_arith)
