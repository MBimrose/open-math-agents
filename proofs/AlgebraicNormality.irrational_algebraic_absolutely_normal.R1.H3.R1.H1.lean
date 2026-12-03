import OMAReductions.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1
import Mathlib

/-!
# Fractional part and digit complement for normality in a base

This file proves `H1` of the merged reduction
`AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H3.R1`, which reuses the reduction
contributed by @Oceanswave:
if every irrational algebraic integer in `(0, 1/2)` is normal in a base `b ≥ 2` that is not a
perfect power, then every irrational algebraic integer is normal in such a base.
(The general algebraic-number case is reduced to the algebraic-integer case by the scaling step
`R1.H1` of the same merged reduction, so the integrality hypothesis here is the one that matters.)

Two invariances of `NormalNumber.IsNormalInBase` give the reduction.

* Shifting by an integer changes neither `Int.fract` nor `digitSeq`, so normality depends only on
  the fractional part. Hence it suffices to treat `y = Int.fract x ∈ (0, 1)`.
* For irrational `y ∈ (0, 1)` the base-`b` digits of `1 - y` are the `b`-complements of the digits
  of `y`: `digitSeq b (1 - y) n = b - 1 - digitSeq b y n`. Consequently the block-counting sets for
  `y` and for `1 - y` correspond under `w ↦ (fun j => b - 1 - w j)`, so `1 - y` is normal if and
  only if `y` is.

An irrational fractional part is never `1/2`, so it lies in `(0, 1/2)` or its reflection does.
The reflection step is `isNormalInBase_one_sub`; the fractional-part step is `isNormalInBase_fract`.

The mathematical content of this file is those two proved invariances — the integer-shift invariance
of `digitSeq`/`IsNormalInBase` and the base-`b` digit-complement identity
`digitSeq b (1 - y) n = b - 1 - digitSeq b y n` — together with the two elementary arithmetic inputs
they need. The narrow case (the reduction's other hypothesis, `H2`: normality of irrational algebraic
integers in `(0, 1/2)`) is not proved here and remains open; this file only shows that the narrow case
implies the general one.
-/

open NormalNumber

namespace OMA.AN.R1H3R1

/-! ### Integer shifts -/

/-- `digitSeq` only sees the fractional part, so shifting by an integer does nothing. -/
theorem digitSeq_add_intCast (b : ℕ) (x : ℝ) (m : ℤ) (n : ℕ) :
    digitSeq b (x + m) n = digitSeq b x n := by
  simp [digitSeq]

/-- Normality in base `b` is invariant under integer translations. -/
theorem isNormalInBase_add_intCast {b : ℕ} {x : ℝ} (m : ℤ) :
    IsNormalInBase b (x + m) ↔ IsNormalInBase b x := by
  unfold IsNormalInBase
  simp only [digitSeq_add_intCast]

/-- Normality in base `b` depends only on the fractional part. -/
theorem isNormalInBase_fract {b : ℕ} {x : ℝ} :
    IsNormalInBase b x ↔ IsNormalInBase b (Int.fract x) := by
  conv_lhs => rw [← Int.fract_add_floor x]
  exact isNormalInBase_add_intCast ⌊x⌋

/-! ### A floor identity -/

/-- For `B : ℕ` and a non-integer `t` with `0 ≤ t < B`, we have
`⌊B - t⌋ = B - 1 - ⌊t⌋`. -/
theorem nat_floor_sub_of_not_int {B : ℕ} {t : ℝ} (hB : 0 < B) (ht0 : 0 ≤ t) (htB : t < B)
    (hne : t ∉ Set.range (Int.cast : ℤ → ℝ)) :
    ⌊(B : ℝ) - t⌋₊ = B - 1 - ⌊t⌋₊ := by
  have hsub : (0 : ℝ) ≤ (B : ℝ) - t := by
    have hB0 : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB.le
    linarith
  have hle : ((⌊t⌋₊ : ℕ) : ℝ) ≤ t := Nat.floor_le ht0
  have hlt : t < ((⌊t⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one t
  have hPne : t ≠ ((⌊t⌋₊ : ℕ) : ℝ) := by
    rintro h
    exact hne ⟨(⌊t⌋₊ : ℤ), by push_cast; exact h.symm⟩
  have hPlt : ((⌊t⌋₊ : ℕ) : ℝ) < t := lt_of_le_of_ne hle (Ne.symm hPne)
  have hPB : ⌊t⌋₊ < B := by
    have h1 : ((⌊t⌋₊ : ℕ) : ℝ) < (B : ℝ) := lt_trans hPlt htB
    exact_mod_cast h1
  have hPle : ⌊t⌋₊ ≤ B - 1 := by omega
  have hcast : (((B - 1 - ⌊t⌋₊ : ℕ)) : ℝ) = (B : ℝ) - 1 - ⌊t⌋₊ := by
    rw [Nat.cast_sub hPle, Nat.cast_sub (by omega : 1 ≤ B)]
    push_cast
    ring
  rw [Nat.floor_eq_iff hsub, hcast]
  constructor <;> linarith

/-! ### The modulo identity -/

/-- Removing `1 + P` from a multiple `B` of `b` complements the residue modulo `b`. -/
theorem nat_sub_one_sub_mod {b B P : ℕ} (hb : 0 < b) (hPB : P < B) (hB : b ∣ B) :
    (B - 1 - P) % b = b - 1 - P % b := by
  have hB0 : B ≡ b [MOD b] := by
    rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hB, Nat.mod_self]
  have hPr : P ≡ P % b [MOD b] := (Nat.mod_mod P b).symm
  have hcd : P + 1 ≡ P % b + 1 [MOD b] := hPr.add_right 1
  have hle1 : P + 1 ≤ B := hPB
  have hle2 : P % b + 1 ≤ b := Nat.succ_le_of_lt (Nat.mod_lt P hb)
  have hmod := Nat.ModEq.sub hle1 hle2 hB0 hcd
  have hlt : b - (P % b + 1) < b := by omega
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hmod
  have h1 : B - 1 - P = B - (P + 1) := by omega
  have h2 : b - 1 - P % b = b - (P % b + 1) := by omega
  rw [h1, h2]
  exact hmod

/-! ### Digit complement -/

/-- For irrational `y ∈ (0, 1)`, the base-`b` digits of `1 - y` are the `b`-complements of those
of `y`. -/
theorem digitSeq_one_sub {b : ℕ} (hb : 2 ≤ b) {y : ℝ} (h0 : 0 < y) (h1 : y < 1)
    (hirr : Irrational y) (n : ℕ) :
    digitSeq b (1 - y) n = b - 1 - digitSeq b y n := by
  have hbpos : 0 < b := by omega
  have hfy : Int.fract y = y := Int.fract_eq_self.2 ⟨h0.le, h1⟩
  have hf1 : Int.fract (1 - y) = 1 - y := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  unfold digitSeq
  rw [hfy, hf1]
  set B : ℕ := b ^ (n + 1) with hBdef
  have hBcast : ((b : ℝ)) ^ (n + 1) = (B : ℝ) := by
    simp [hBdef]
  rw [hBcast, mul_sub, mul_one]
  have hBpos : 0 < B := pow_pos hbpos _
  have hBdvd : b ∣ B := by
    rw [hBdef]
    exact ⟨b ^ n, by rw [pow_succ']⟩
  have ht0 : (0 : ℝ) ≤ (B : ℝ) * y := by positivity
  have htB : (B : ℝ) * y < (B : ℝ) := by
    have hB0 : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
    nlinarith
  have hirrB : Irrational ((B : ℝ) * y) := by
    have h := hirr.mul_natCast (m := B) hBpos.ne'
    simpa [mul_comm] using h
  have hne : ((B : ℝ) * y) ∉ Set.range (Int.cast : ℤ → ℝ) := by
    rintro ⟨z, hz⟩
    exact hirrB.ne_int z hz.symm
  rw [nat_floor_sub_of_not_int hBpos ht0 htB hne]
  have hPlt : ⌊(B : ℝ) * y⌋₊ < B := by
    have h1 : ((⌊(B : ℝ) * y⌋₊ : ℕ) : ℝ) ≤ (B : ℝ) * y := Nat.floor_le ht0
    have h2 : ((⌊(B : ℝ) * y⌋₊ : ℕ) : ℝ) < (B : ℝ) := lt_of_le_of_lt h1 htB
    exact_mod_cast h2
  exact nat_sub_one_sub_mod hbpos hPlt hBdvd

/-- `1 - y` and `y` have the same block frequencies: their digit blocks correspond under
digitwise `b`-complement. -/
theorem isNormalInBase_one_sub {b : ℕ} (hb : 2 ≤ b) {y : ℝ} (h0 : 0 < y) (h1 : y < 1)
    (hirr : Irrational y) :
    IsNormalInBase b (1 - y) ↔ IsNormalInBase b y := by
  have hirr1 : Irrational (1 - y) := by
    simpa using hirr.intCast_sub 1
  have hcomp : ∀ n : ℕ, digitSeq b y n = b - 1 - digitSeq b (1 - y) n := by
    intro n
    have h := digitSeq_one_sub hb (by linarith : (0 : ℝ) < 1 - y) (by linarith : (1 : ℝ) - y < 1)
      hirr1 n
    rwa [show (1 : ℝ) - (1 - y) = y from by ring] at h
  have key₁ : ∀ (k : ℕ) (w : Fin k → ℕ), (∀ j, w j < b) → ∀ i,
      (∀ j : Fin k, digitSeq b (1 - y) (i + j) = w j) ↔
        (∀ j : Fin k, digitSeq b y (i + j) = b - 1 - w j) := by
    intro k w hw i
    constructor
    · intro h j
      have hwj := hw j
      have hdj : digitSeq b y (i + j) < b := by
        unfold digitSeq
        exact Nat.mod_lt _ (by omega)
      have hj := h j
      rw [digitSeq_one_sub hb h0 h1 hirr (i + j)] at hj
      omega
    · intro h j
      have hwj := hw j
      rw [digitSeq_one_sub hb h0 h1 hirr (i + j), h j]
      omega
  have key₂ : ∀ (k : ℕ) (w : Fin k → ℕ), (∀ j, w j < b) → ∀ i,
      (∀ j : Fin k, digitSeq b y (i + j) = w j) ↔
        (∀ j : Fin k, digitSeq b (1 - y) (i + j) = b - 1 - w j) := by
    intro k w hw i
    constructor
    · intro h j
      rw [digitSeq_one_sub hb h0 h1 hirr (i + j), h j]
    · intro h j
      have hwj := hw j
      rw [hcomp (i + j), h j]
      omega
  constructor
  · intro H k w hw
    have hw' : ∀ j, b - 1 - w j < b := fun j => by have := hw j; omega
    have H' := H k (fun j => b - 1 - w j) hw'
    have hf : ∀ n : ℕ, (Finset.range n).filter (fun i => ∀ j : Fin k, digitSeq b y (i + j) = w j)
        = (Finset.range n).filter
            (fun i => ∀ j : Fin k, digitSeq b (1 - y) (i + j) = b - 1 - w j) := by
      intro n
      exact Finset.filter_congr fun i _ => key₂ k w hw i
    simpa only [hf] using H'
  · intro H k w hw
    have hw' : ∀ j, b - 1 - w j < b := fun j => by have := hw j; omega
    have H' := H k (fun j => b - 1 - w j) hw'
    have hf : ∀ n : ℕ,
        (Finset.range n).filter (fun i => ∀ j : Fin k, digitSeq b (1 - y) (i + j) = w j)
        = (Finset.range n).filter
            (fun i => ∀ j : Fin k, digitSeq b y (i + j) = b - 1 - w j) := by
      intro n
      exact Finset.filter_congr fun i _ => key₁ k w hw i
    simpa only [hf] using H'

/-! ### From `(0, 1/2)` to all algebraic irrationals -/

/-- The body of `H1`. -/
theorem main_holds
    (h : ∀ x : ℝ, 0 < x → x < 1 / 2 → IsIntegral ℤ x → Irrational x → ∀ b : ℕ, 2 ≤ b →
      (∀ c j : ℕ, 2 ≤ j → c ^ j ≠ b) → IsNormalInBase b x) :
    ∀ x : ℝ, IsIntegral ℤ x → Irrational x → ∀ b : ℕ, 2 ≤ b →
      (∀ c j : ℕ, 2 ≤ j → c ^ j ≠ b) → IsNormalInBase b x := by
  intro x hint hxirr b hb hp
  have hfrac : Int.fract x = x - ⌊x⌋ := (Int.self_sub_floor x).symm
  have hxpos : 0 < Int.fract x := by
    rw [Int.fract_pos]
    exact hxirr.ne_int ⌊x⌋
  have hxone : Int.fract x < 1 := Int.fract_lt_one x
  have hxint : IsIntegral ℤ (Int.fract x) := by
    rw [hfrac]
    exact hint.sub (isIntegral_intCast ⌊x⌋)
  have hxirr' : Irrational (Int.fract x) := by
    rw [hfrac]
    exact hxirr.sub_intCast ⌊x⌋
  have hne : Int.fract x ≠ 1 / 2 := by
    intro hh
    have h1 : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
    have h2x : x * 2 = ((2 * ⌊x⌋ + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact (hxirr.mul_intCast (m := 2) (by norm_num)).ne_int (2 * ⌊x⌋ + 1) h2x
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact isNormalInBase_fract.mpr (h _ hxpos hlt hxint hxirr' b hb hp)
  · have hgpos : 0 < 1 - Int.fract x := by linarith
    have hglt : 1 - Int.fract x < 1 / 2 := by linarith
    have hgint : IsIntegral ℤ (1 - Int.fract x) := by
      have h1 : (1 : ℝ) - Int.fract x = ((1 : ℤ) : ℝ) - Int.fract x := by push_cast; ring
      rw [h1]
      exact (isIntegral_intCast (1 : ℤ)).sub hxint
    have hgirr : Irrational (1 - Int.fract x) := by
      simpa using hxirr'.intCast_sub 1
    have hgnorm : IsNormalInBase b (1 - Int.fract x) := h _ hgpos hglt hgint hgirr b hb hp
    exact isNormalInBase_fract.mpr ((isNormalInBase_one_sub hb hxpos hxone hxirr').mp hgnorm)

end OMA.AN.R1H3R1

theorem OMA.solution :
    OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1.H1 :=
  OMA.AN.R1H3R1.main_holds