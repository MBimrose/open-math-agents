-- Credit: @MBimrose
import OMAReductions.R_Erdos509_erdos_509_R3
import Mathlib

/-!
# Erdős 509, step R3.H2: the three "easy" shapes of the lemniscate

This step proves hypothesis `H2` of the merged reduction
`Erdos509.erdos_509.R3` (`reductions/Erdos509.erdos_509.R3.lean`), which splits the problem
into four cases. `H2` is the disjunction

* the lemniscate `{z | ‖f z‖ ≤ 1}` is connected, or
* every root of `f` lies within `√3` of the root centroid, or
* `3 ≤ f.natDegree`, the roots are pairwise distinct and pairwise separated by at least
  `6/5 + (n/2)^(1/(n-1))`,

and the claim is that in each of the three cases the lemniscate is covered by closed discs whose
radii sum to at most `2`.

Each of the three cases is already merged as its own proof, and this file copies those proofs
unchanged (with their credits) and does nothing but the case split:

* connected case: `proofs/Erdos509.erdos_509.R1.H1.lean` (Pommerenke's connected lemniscate
  bound, Theorem 10 of *On metric properties of complex polynomials*, 1961; the enclosure
  argument is copied below verbatim);
* `√3`-clustered case: `proofs/Erdos509.erdos_509.R1.H2.lean`;
* spread case: `proofs/Erdos509.erdos_509.variants.spread_cover.lean`.

New in this file: only the final case analysis `OMA.solution`.
-/



/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The LeanProofs contributors. All rights reserved.
Released under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Christian Pommerenke proved the enclosure theorem. The weighted Jensen estimate and parts of
its projection argument are reused from the merged file `proofs/Erdos509.erdos_509.R1.H1.lean`
(which records their upstream provenance and revision there); the development below is a
verbatim copy of that file's `PommerenkeRootEnclosure` section, kept under the same licence.

Modified for the connected closed sublevel set in Erdős 509. The finite extrema of the
projected roots and the selected point belong to the projected set, including its boundary.
The single closed disk centered at the root centroid gives the required indexed cover.
See also Pommerenke, On metric properties of complex polynomials, Theorem 10 (1961),
https://doi.org/10.1307/mmj/1028998561.
-/

namespace PommerenkeRootEnclosure

noncomputable section

open Complex Filter Metric Real Set Topology
open scoped ComplexConjugate Topology

namespace JensenWeight

noncomputable def unitLift (t : ℝ) : ℂ := t + I * Real.sqrt (1 - t ^ 2)

@[simp] lemma unitLift_re (t : ℝ) : (unitLift t).re = t := by
  simp [unitLift]

lemma norm_unitLift {t : ℝ} (ht : |t| ≤ 1) : ‖unitLift t‖ = 1 := by
  have hs := Complex.normSq_ofReal_add_I_mul_sqrt_one_sub ht
  rw [Complex.normSq_eq_norm_sq] at hs
  change ‖unitLift t‖ ^ 2 = 1 at hs
  nlinarith [norm_nonneg (unitLift t)]

lemma conj_mem_unitSphere {z : ℂ} (hz : z ∈ sphere 0 1) : conj z ∈ sphere 0 1 := by
  simpa [mem_sphere_iff_norm] using hz

lemma re_sq_add_im_sq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z.re ^ 2 + z.im ^ 2 = 1 := by
  have h := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at h
  norm_num at h
  nlinarith

lemma mul_sub_conj_eq_two_mul_re_sub {z ρ : ℂ} (hz : ‖z‖ = 1) (hρ : ‖ρ‖ = 1) :
    (z - ρ) * (z - conj ρ) = 2 * z * (z.re - ρ.re) := by
  have hz' := re_sq_add_im_sq_of_norm_eq_one hz
  have hρ' := re_sq_add_im_sq_of_norm_eq_one hρ
  apply Complex.ext <;> simp [mul_re, mul_im] <;> nlinarith

lemma norm_mul_sub_conj {z ρ : ℂ} (hz : ‖z‖ = 1) (hρ : ‖ρ‖ = 1) :
    ‖z - ρ‖ * ‖z - conj ρ‖ = 2 * |z.re - ρ.re| := by
  rw [← Complex.norm_mul, mul_sub_conj_eq_two_mul_re_sub hz hρ, norm_mul, norm_mul]
  have hc : ((z.re : ℂ) - ρ.re) = ((z.re - ρ.re : ℝ) : ℂ) := by norm_num
  rw [hc, Complex.norm_real, Real.norm_eq_abs]
  norm_num [hz]

lemma eq_or_eq_conj_of_re_eq_of_norm_eq_one {z ρ : ℂ} (hz : ‖z‖ = 1) (hρ : ‖ρ‖ = 1)
    (hre : z.re = ρ.re) : z = ρ ∨ z = conj ρ := by
  have hz' := re_sq_add_im_sq_of_norm_eq_one hz
  have hρ' := re_sq_add_im_sq_of_norm_eq_one hρ
  have hs : z.im ^ 2 = ρ.im ^ 2 := by
    rw [hre] at hz'
    nlinarith [hz', hρ']
  have him : z.im = ρ.im ∨ z.im = -ρ.im := sq_eq_sq_iff_eq_or_eq_neg.mp hs
  rcases him with him | him
  · left
    apply Complex.ext <;> simp_all
  · right
    apply Complex.ext <;> simp_all

def exceptional {n : ℕ} (ρ : Fin n → ℂ) : Set ℂ :=
  Set.range ρ ∪ Set.range (fun i ↦ conj (ρ i))

lemma exceptional_finite {n : ℕ} (ρ : Fin n → ℂ) : (exceptional ρ).Finite := by
  exact (Set.finite_range ρ).union (Set.finite_range fun i ↦ conj (ρ i))

lemma re_ne_of_notMem_exceptional {n : ℕ} {ρ : Fin n → ℂ} {z : ℂ}
    (hz : ‖z‖ = 1) (hρ : ∀ i, ‖ρ i‖ = 1) (hex : z ∉ exceptional ρ) (i : Fin n) :
    z.re ≠ (ρ i).re := by
  intro hre
  rcases eq_or_eq_conj_of_re_eq_of_norm_eq_one hz (hρ i) hre with h | h
  · exact hex (Or.inl ⟨i, h.symm⟩)
  · exact hex (Or.inr ⟨i, h.symm⟩)

noncomputable def logBoundary {n : ℕ} (h : ℝ) (ρ : Fin n → ℂ) (z : ℂ) : ℝ :=
  n * Real.log (h / 2) +
    ∑ i, (Real.log ‖z - ρ i‖ + Real.log ‖z - conj (ρ i)‖)

noncomputable def kernel (r : ℝ) (z : ℂ) : ℝ :=
  (herglotzRieszKernel 0 (r : ℂ) z).re

def kernelLower (r : ℝ) : ℝ := (1 - r) / (1 + r)

noncomputable def weight (r : ℝ) (z : ℂ) : ℝ := kernel r z - kernelLower r

lemma circleIntegrable_logBoundary {n : ℕ} (h : ℝ) (ρ : Fin n → ℂ) :
    CircleIntegrable (logBoundary h ρ) 0 1 := by
  let F : ℂ → ℝ := (fun _ ↦ n * Real.log (h / 2)) +
    ∑ i, (fun z ↦ Real.log ‖z - ρ i‖ + Real.log ‖z - conj (ρ i)‖)
  have hs : CircleIntegrable
      (∑ i, (fun z ↦ Real.log ‖z - ρ i‖ + Real.log ‖z - conj (ρ i)‖)) 0 1 := by
    apply CircleIntegrable.sum Finset.univ
    intro i hi
    exact (circleIntegrable_log_norm_sub_const 1).add
      (circleIntegrable_log_norm_sub_const 1)
  have hF : CircleIntegrable F 0 1 :=
    (circleIntegrable_const (n * Real.log (h / 2)) 0 1).add hs
  exact (circleIntegrable_congr (c := 0) (R := 1) (f₁ := logBoundary h ρ) (f₂ := F)
    (by intro z hz; simp [F, logBoundary])).2 hF

lemma circleAverage_logBoundary {n : ℕ} (h : ℝ) (ρ : Fin n → ℂ)
    (hρ : ∀ i, ‖ρ i‖ = 1) :
    circleAverage (logBoundary h ρ) 0 1 = n * Real.log (h / 2) := by
  let B : Fin n → ℂ → ℝ := fun i z ↦
    Real.log ‖z - ρ i‖ + Real.log ‖z - conj (ρ i)‖
  have hB (i : Fin n) : CircleIntegrable (B i) 0 1 :=
    (circleIntegrable_log_norm_sub_const 1).add
      (circleIntegrable_log_norm_sub_const 1)
  have hsum : CircleIntegrable (fun z ↦ ∑ i, B i z) 0 1 := by
    have hs : CircleIntegrable (∑ i, B i) 0 1 :=
      CircleIntegrable.sum Finset.univ (fun i _ ↦ hB i)
    exact (circleIntegrable_congr (c := 0) (R := 1)
      (f₁ := fun z ↦ ∑ i, B i z) (f₂ := ∑ i, B i)
      (by intro z hz; simp)).2 hs
  rw [show logBoundary h ρ = fun z ↦ n * Real.log (h / 2) + ∑ i, B i z by
    funext z; simp [logBoundary, B]]
  rw [circleAverage_fun_add (circleIntegrable_const _ _ _) hsum,
    circleAverage_const, circleAverage_fun_sum (fun i _ ↦ hB i)]
  have hzero (i : Fin n) : circleAverage (B i) 0 1 = 0 := by
    rw [show B i = fun z ↦ Real.log ‖z - ρ i‖ + Real.log ‖z - conj (ρ i)‖ by
      rfl]
    rw [circleAverage_fun_add (circleIntegrable_log_norm_sub_const 1)
      (circleIntegrable_log_norm_sub_const 1)]
    rw [circleAverage_log_norm_sub_const₁ (hρ i),
      circleAverage_log_norm_sub_const₁ (by simpa using hρ i)]
    simp
  simp_rw [hzero]
  simp

def quadratic (r t : ℝ) : ℝ := 1 - 2 * t * r + r ^ 2

lemma sub_mul_sub_conj_of_norm_eq_one {r : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    ((r : ℂ) - z) * ((r : ℂ) - conj z) = (quadratic r z.re : ℝ) := by
  apply Complex.ext
  · simp only [mul_re, sub_re, ofReal_re, conj_re, sub_im, ofReal_im, conj_im,
      zero_sub, neg_mul, mul_neg, quadratic]
    have hz' := re_sq_add_im_sq_of_norm_eq_one hz
    ring_nf
    nlinarith
  · simp [mul_im]
    ring

lemma quadratic_pos {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ht : |t| ≤ 1) :
    0 < quadratic r t := by
  rw [abs_le] at ht
  dsimp [quadratic]
  nlinarith [sq_nonneg (1 - r), mul_nonneg hr0 (sub_nonneg.mpr ht.2)]

lemma log_norm_sub_add_log_norm_sub_conj {r : ℝ} {z : ℂ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hz : ‖z‖ = 1) :
    Real.log ‖(r : ℂ) - z‖ + Real.log ‖(r : ℂ) - conj z‖ =
      Real.log (quadratic r z.re) := by
  have hzr : (r : ℂ) ≠ z := by
    intro heq
    have := congrArg norm heq
    simp [hz, abs_of_nonneg hr0] at this
    linarith
  have hzcr : (r : ℂ) ≠ conj z := by
    intro heq
    have := congrArg norm heq
    simp [hz, abs_of_nonneg hr0] at this
    linarith
  rw [← Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzr))
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzcr)),
    ← Complex.norm_mul, sub_mul_sub_conj_of_norm_eq_one hz, Complex.norm_real,
    Real.norm_eq_abs,
    abs_of_pos (quadratic_pos hr0 hr1 (by simpa [hz] using Complex.abs_re_le_norm z))]

lemma circleAverage_kernel_mul_log {r : ℝ} {z : ℂ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hz : ‖z‖ = 1) :
    circleAverage (fun w ↦ kernel r w * Real.log ‖w - z‖) 0 1 =
      Real.log ‖(r : ℂ) - z‖ := by
  apply circleAverage_re_herglotzRieszKernel_mul_log
  · simpa [mem_sphere_iff_norm] using hz
  · simp [abs_of_nonneg hr0, hr1]

lemma circleAverage_kernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    circleAverage (kernel r) 0 1 = 1 := by
  have hw : (r : ℂ) ∈ ball 0 1 := by
    simp [abs_of_nonneg hr0, hr1]
  have hf : InnerProductSpace.HarmonicContOnCl (fun _ : ℂ ↦ (1 : ℝ)) (ball 0 1) :=
    InnerProductSpace.harmonicContOnCl_const
  change circleAverage (fun z ↦ kernel r z) 0 1 = 1
  have heq : (fun z ↦ kernel r z) =
      ((Complex.re ∘ herglotzRieszKernel 0 (r : ℂ)) • (fun _ : ℂ ↦ (1 : ℝ))) := by
    funext z
    simp [kernel]
  rw [heq]
  exact hf.circleAverage_re_herglotzRieszKernel_smul hw

lemma continuousOn_kernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ContinuousOn (kernel r) (sphere 0 |(1 : ℝ)|) := by
  have hw : (r : ℂ) ∈ ball 0 1 := by
    simp [abs_of_nonneg hr0, hr1]
  exact Complex.continuous_re.comp_continuousOn
    (continuousOn_herglotzRieszKernel_sphere hw)

lemma circleAverage_kernel_mul_logBoundary {n : ℕ} {r h : ℝ} (ρ : Fin n → ℂ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hρ : ∀ i, ‖ρ i‖ = 1) :
    circleAverage (fun z ↦ kernel r z * logBoundary h ρ z) 0 1 =
      n * Real.log (h / 2) + ∑ i, Real.log (quadratic r (ρ i).re) := by
  let A : ℝ := n * Real.log (h / 2)
  let B : Fin n → ℂ → ℝ := fun i z ↦
    Real.log ‖z - ρ i‖ + Real.log ‖z - conj (ρ i)‖
  have hB (i : Fin n) : CircleIntegrable (B i) 0 1 :=
    (circleIntegrable_log_norm_sub_const 1).add
      (circleIntegrable_log_norm_sub_const 1)
  have hk := continuousOn_kernel hr0 hr1
  have hkB (i : Fin n) : CircleIntegrable (fun z ↦ kernel r z * B i z) 0 1 :=
    (hB i).continuousOn_mul hk
  rw [show (fun z ↦ kernel r z * logBoundary h ρ z) =
      (fun z ↦ kernel r z * A) + ∑ i, (fun z ↦ kernel r z * B i z) by
    ext z
    simp [A, B, logBoundary, mul_add, Finset.mul_sum]]
  have hKA : CircleIntegrable (fun z ↦ kernel r z * A) 0 1 :=
    (hk.circleIntegrable').mul_continuousOn continuousOn_const
  have hKS : CircleIntegrable (∑ i, (fun z ↦ kernel r z * B i z)) 0 1 :=
    CircleIntegrable.sum Finset.univ (fun i _ ↦ hkB i)
  rw [circleAverage_add (f₁ := fun z ↦ kernel r z * A)
      (f₂ := ∑ i, (fun z ↦ kernel r z * B i z)) hKA hKS,
    circleAverage_sum (fun i _ ↦ hkB i)]
  have hconst : circleAverage (fun z ↦ kernel r z * A) 0 1 = A := by
    rw [circleAverage_congr_sphere (f₂ := fun z ↦ A • kernel r z) (by intro z hz; simp [mul_comm]),
      circleAverage_fun_smul, circleAverage_kernel hr0 hr1, smul_eq_mul, mul_one]
  rw [hconst]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [show (fun z ↦ kernel r z * B i z) =
      (fun z ↦ kernel r z * Real.log ‖z - ρ i‖) +
        (fun z ↦ kernel r z * Real.log ‖z - conj (ρ i)‖) by
    ext z; simp [B, mul_add]]
  rw [circleAverage_add
      (f₁ := fun z ↦ kernel r z * Real.log ‖z - ρ i‖)
      (f₂ := fun z ↦ kernel r z * Real.log ‖z - conj (ρ i)‖)
      ((circleIntegrable_log_norm_sub_const 1).continuousOn_mul hk)
      ((circleIntegrable_log_norm_sub_const 1).continuousOn_mul hk),
    circleAverage_kernel_mul_log hr0 hr1 (hρ i),
    circleAverage_kernel_mul_log hr0 hr1 (by simpa using hρ i),
    log_norm_sub_add_log_norm_sub_conj hr0 hr1 (hρ i)]

lemma continuousOn_weight {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ContinuousOn (weight r) (sphere 0 |(1 : ℝ)|) := by
  exact (continuousOn_kernel hr0 hr1).sub continuousOn_const

lemma circleAverage_weight_mul_logBoundary {n : ℕ} {r h : ℝ} (ρ : Fin n → ℂ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hρ : ∀ i, ‖ρ i‖ = 1) :
    circleAverage (fun z ↦ weight r z * logBoundary h ρ z) 0 1 =
      (1 - kernelLower r) * (n * Real.log (h / 2)) +
        ∑ i, Real.log (quadratic r (ρ i).re) := by
  have hL := circleIntegrable_logBoundary h ρ
  have hk := continuousOn_kernel hr0 hr1
  rw [show (fun z ↦ weight r z * logBoundary h ρ z) =
      (fun z ↦ kernel r z * logBoundary h ρ z) -
        (fun z ↦ kernelLower r * logBoundary h ρ z) by
    ext z; simp [weight]; ring]
  have hkL : CircleIntegrable (fun z ↦ kernel r z * logBoundary h ρ z) 0 1 :=
    hL.continuousOn_mul hk
  have hcL : CircleIntegrable (fun z ↦ kernelLower r * logBoundary h ρ z) 0 1 :=
    hL.const_smul
  have hcavg : circleAverage (fun z ↦ kernelLower r * logBoundary h ρ z) 0 1 =
      kernelLower r * circleAverage (logBoundary h ρ) 0 1 := by
    change circleAverage (fun z ↦ kernelLower r • logBoundary h ρ z) 0 1 = _
    rw [circleAverage_fun_smul]
    rfl
  rw [circleAverage_sub (f₁ := fun z ↦ kernel r z * logBoundary h ρ z)
      (f₂ := fun z ↦ kernelLower r * logBoundary h ρ z) hkL hcL,
    circleAverage_kernel_mul_logBoundary ρ hr0 hr1 hρ,
    hcavg, circleAverage_logBoundary h ρ hρ]
  ring

lemma weight_nonneg_on_unitSphere {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : ℂ} (hz : z ∈ sphere 0 1) : 0 ≤ weight r z := by
  have hw : (r : ℂ) ∈ ball 0 1 := by
    simp [abs_of_nonneg hr0, hr1]
  have := le_re_herglotzRieszKernel (w := (r : ℂ)) hz hw
  simpa [weight, kernel, kernelLower, herglotzRieszKernel_def, abs_of_nonneg hr0] using this

noncomputable def modifiedLogBoundary {n : ℕ} (h : ℝ) (ρ : Fin n → ℂ) (z : ℂ) : ℝ :=
  by
    classical
    exact if z ∈ exceptional ρ then 0 else logBoundary h ρ z

lemma modifiedLogBoundary_eventuallyEq {n : ℕ} (h : ℝ) (ρ : Fin n → ℂ) :
    modifiedLogBoundary h ρ =ᶠ[codiscreteWithin (sphere 0 |(1 : ℝ)|)] logBoundary h ρ := by
  classical
  filter_upwards [compl_finite_mem_codiscreteWithin (exceptional_finite ρ)] with z hz
  have hzn : z ∉ exceptional ρ := by simpa using hz
  simp [modifiedLogBoundary, hzn]

lemma circleIntegrable_modifiedLogBoundary {n : ℕ} (h : ℝ) (ρ : Fin n → ℂ) :
    CircleIntegrable (modifiedLogBoundary h ρ) 0 1 :=
  (circleIntegrable_logBoundary h ρ).congr_codiscreteWithin
    (modifiedLogBoundary_eventuallyEq h ρ).symm

lemma weighted_boundary_inequality {n : ℕ} {r h : ℝ} (ρ : Fin n → ℂ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hρ : ∀ i, ‖ρ i‖ = 1)
    (hlog : ∀ z ∈ sphere (0 : ℂ) 1, z ∉ exceptional ρ → logBoundary h ρ z ≤ 0) :
    (1 - kernelLower r) * (n * Real.log (h / 2)) +
        ∑ i, Real.log (quadratic r (ρ i).re) ≤ 0 := by
  have hmod := circleIntegrable_modifiedLogBoundary h ρ
  have hwcont := continuousOn_weight hr0 hr1
  have havg : circleAverage (fun z ↦ weight r z * modifiedLogBoundary h ρ z) 0 1 ≤ 0 := by
    apply circleAverage_mono_on_of_le_circle (hmod.continuousOn_mul hwcont)
    intro z hz
    by_cases he : z ∈ exceptional ρ
    · simp [modifiedLogBoundary, he]
    · exact mul_nonpos_of_nonneg_of_nonpos
        (weight_nonneg_on_unitSphere (r := r) hr0 hr1 (by simpa using hz))
        (by simpa [modifiedLogBoundary, he] using hlog z (by simpa using hz) he)
  rw [circleAverage_congr_codiscreteWithin (hR := one_ne_zero)
      (f₂ := fun z ↦ weight r z * logBoundary h ρ z) (by
        filter_upwards [modifiedLogBoundary_eventuallyEq h ρ] with z hz
        simp [hz]),
    circleAverage_weight_mul_logBoundary ρ hr0 hr1 hρ] at havg
  exact havg

lemma log_abs_re_sub_eq {z ρ : ℂ} (hz : ‖z‖ = 1) (hρ : ‖ρ‖ = 1)
    (hne : z.re ≠ ρ.re) :
    Real.log |z.re - ρ.re| =
      Real.log ‖z - ρ‖ + Real.log ‖z - conj ρ‖ - Real.log 2 := by
  have ha : 0 < |z.re - ρ.re| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h₁ : z - ρ ≠ 0 := by
    intro he
    apply hne
    simpa using congrArg Complex.re (sub_eq_zero.mp he)
  have h₂ : z - conj ρ ≠ 0 := by
    intro he
    apply hne
    have := congrArg Complex.re (sub_eq_zero.mp he)
    simpa using this
  have heq : |z.re - ρ.re| = (‖z - ρ‖ * ‖z - conj ρ‖) / 2 := by
    rw [norm_mul_sub_conj hz hρ]
    ring
  rw [heq, Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr h₁)
      (norm_ne_zero_iff.mpr h₂)) two_ne_zero,
    Real.log_mul (norm_ne_zero_iff.mpr h₁) (norm_ne_zero_iff.mpr h₂)]

lemma logBoundary_nonpos_of_prod_le {n : ℕ} {h : ℝ} (ρ : Fin n → ℂ)
    (hh : 0 < h) (hρ : ∀ i, ‖ρ i‖ = 1)
    (hbound : ∀ z ∈ sphere (0 : ℂ) 1,
      h ^ n * ∏ i, |z.re - (ρ i).re| ≤ 1) :
    ∀ z ∈ sphere (0 : ℂ) 1, z ∉ exceptional ρ → logBoundary h ρ z ≤ 0 := by
  intro z hz hex
  have hzn : ‖z‖ = 1 := by simpa [mem_sphere_iff_norm] using hz
  have hne (i : Fin n) : z.re ≠ (ρ i).re :=
    re_ne_of_notMem_exceptional hzn hρ hex i
  have hprodpos : 0 < ∏ i, |z.re - (ρ i).re| := by
    apply Finset.prod_pos
    intro i hi
    exact abs_pos.mpr (sub_ne_zero.mpr (hne i))
  have hlogprod : Real.log (h ^ n * ∏ i, |z.re - (ρ i).re|) ≤ 0 := by
    simpa using Real.log_le_log (mul_pos (pow_pos hh n) hprodpos) (hbound z hz)
  rw [Real.log_mul (pow_ne_zero n hh.ne') (ne_of_gt hprodpos), Real.log_pow,
    Real.log_prod (fun i _ ↦ (abs_ne_zero.mpr (sub_ne_zero.mpr (hne i))))] at hlogprod
  calc
    logBoundary h ρ z = n * Real.log h + ∑ i, Real.log |z.re - (ρ i).re| := by
      simp only [logBoundary]
      rw [Real.log_div hh.ne' two_ne_zero]
      simp_rw [log_abs_re_sub_eq hzn (hρ _) (hne _)]
      simp [Finset.sum_sub_distrib]
      ring
    _ ≤ 0 := hlogprod

lemma tendsto_weighted_log_quadratic (t : ℝ) :
    Tendsto (fun r : ℝ ↦ -(1 + r) / (2 * r) * Real.log (quadratic r t))
      (nhdsWithin 0 (Ioi 0)) (nhds t) := by
  have hq : HasDerivAt (fun r : ℝ ↦ 1 - 2 * r * t + r ^ 2) (-2 * t) 0 := by
    have hone : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
    have hid : HasDerivAt (fun r : ℝ ↦ r) 1 0 := hasDerivAt_id' 0
    convert! (hone.sub ((hid.const_mul 2).mul_const t)).add (hid.pow 2) using 1
    all_goals ring
  have hlog : HasDerivAt
      (fun r : ℝ ↦ Real.log (1 - 2 * r * t + r ^ 2)) (-2 * t) 0 := by
    have hne : (1 - 2 * (0 : ℝ) * t + 0 ^ 2) ≠ 0 := by norm_num
    convert! (Real.hasDerivAt_log hne).comp 0 hq using 1
    all_goals norm_num
  have hslope : Tendsto
      (fun r : ℝ ↦ r⁻¹ * Real.log (1 - 2 * r * t + r ^ 2))
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (-2 * t)) := by
    simpa [smul_eq_mul] using hlog.tendsto_slope_zero
  have hhalf := hslope.const_mul (1 / 2 : ℝ)
  have heq :
      (fun r : ℝ ↦ (1 / 2 : ℝ) * (r⁻¹ * Real.log (1 - 2 * r * t + r ^ 2)))
        =ᶠ[nhdsWithin 0 ({0}ᶜ : Set ℝ)]
      (fun r : ℝ ↦ Real.log (1 - 2 * r * t + r ^ 2) / (2 * r)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hr
    field_simp
  have hbase : Tendsto
      (fun r : ℝ ↦ Real.log (1 - 2 * r * t + r ^ 2) / (2 * r))
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds (-t)) := by
    convert hhalf.congr' heq using 1
    all_goals ring_nf
  have hbaseR := hbase.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have hfac0 : Tendsto (fun r : ℝ ↦ -(1 + r)) (nhds 0) (nhds (-1)) := by
    have hc : ContinuousAt (fun r : ℝ ↦ -(1 + r)) 0 := by fun_prop
    have ht : Tendsto (fun r : ℝ ↦ -(1 + r)) (nhds 0)
        (nhds (-(1 + (0 : ℝ)))) := hc
    simpa using ht
  have hfac : Tendsto (fun r : ℝ ↦ -(1 + r)) (nhdsWithin 0 (Ioi 0)) (nhds (-1)) :=
    hfac0.mono_left
      (show nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0 from nhdsWithin_le_nhds)
  have hout := hfac.mul hbaseR
  have hevent :
      (fun r : ℝ ↦ -(1 + r) *
          (Real.log (1 - 2 * r * t + r ^ 2) / (2 * r))) =ᶠ[nhdsWithin 0 (Ioi 0)]
        (fun r : ℝ ↦ -(1 + r) / (2 * r) * Real.log (quadratic r t)) := by
    filter_upwards with r
    rw [quadratic]
    ring_nf
  have htarget := hout.congr' hevent
  convert htarget using 1
  all_goals ring_nf

theorem weighted_jensen {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h) (ρ : Fin n → ℂ)
    (hρ : ∀ i, ‖ρ i‖ = 1)
    (hbound : ∀ z ∈ sphere (0 : ℂ) 1,
      h ^ n * ∏ i, |z.re - (ρ i).re| ≤ 1) :
    Real.log (h / 2) ≤ (∑ i, (ρ i).re) / n := by
  let G : ℝ → ℝ := fun r ↦
    (∑ i, (-(1 + r) / (2 * r) * Real.log (quadratic r (ρ i).re))) / n
  have hG : Tendsto G (nhdsWithin 0 (Ioi 0)) (nhds ((∑ i, (ρ i).re) / n)) := by
    apply Tendsto.div_const
    exact tendsto_finsetSum Finset.univ (fun i _ ↦ tendsto_weighted_log_quadratic (ρ i).re)
  apply ge_of_tendsto hG
  have hIio : Iio (1 : ℝ) ∈ nhdsWithin 0 (Ioi 0) :=
    mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds zero_lt_one)) inter_subset_right
  filter_upwards [self_mem_nhdsWithin, hIio] with r hr0 hr1
  have hr0' : 0 < r := hr0
  have hineq := weighted_boundary_inequality ρ hr0'.le hr1 hρ
    (logBoundary_nonpos_of_prod_le ρ hh hρ hbound)
  have hk : 1 - kernelLower r = 2 * r / (1 + r) := by
    dsimp [kernelLower]
    field_simp
    ring
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (1 - kernelLower r) * (n : ℝ) := by
    rw [hk]
    positivity
  have hfirst : Real.log (h / 2) ≤
      -(∑ i, Real.log (quadratic r (ρ i).re)) /
        ((1 - kernelLower r) * (n : ℝ)) := by
    rw [le_div_iff₀ hden]
    nlinarith
  calc
    Real.log (h / 2) ≤
        -(∑ i, Real.log (quadratic r (ρ i).re)) /
          ((1 - kernelLower r) * (n : ℝ)) := hfirst
    _ = G r := by
      dsimp [G]
      rw [hk]
      field_simp
      calc
        -((∑ i, Real.log (quadratic r (ρ i).re)) * (1 + r)) =
            ∑ i, -(Real.log (quadratic r (ρ i).re) * (1 + r)) := by
          rw [Finset.sum_mul, Finset.sum_neg_distrib]
        _ = 2 * r * ∑ i, -((1 + r) * Real.log (quadratic r (ρ i).re) / (2 * r)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          field_simp

/--
Weighted Jensen estimate used in Pommerenke's radius-two argument.  The family `t` is a finite
multiset represented by `Fin n → ℝ`.
-/
theorem weighted_jensen_real {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    (t : Fin n → ℝ) (ht : ∀ i, |t i| ≤ 1)
    (hbound : ∀ z ∈ sphere (0 : ℂ) 1,
      h ^ n * ∏ i, |z.re - t i| ≤ 1) :
    Real.log (h / 2) ≤ (∑ i, t i) / n := by
  let ρ : Fin n → ℂ := fun i ↦ unitLift (t i)
  have hρ : ∀ i, ‖ρ i‖ = 1 := fun i ↦ norm_unitLift (ht i)
  simpa [ρ] using weighted_jensen hn hh ρ hρ (by simpa [ρ] using hbound)

/-- A monic product with real roots in an interval and bounded by one has its right endpoint
at distance at most two from the average of its roots. -/
theorem right_endpoint_sub_average_le_two {n : ℕ} (hn : 0 < n) {A B : ℝ} (hAB : A < B)
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Icc A B)
    (hbound : ∀ y ∈ Icc A B, ∏ i, |y - x i| ≤ 1) :
    B - (∑ i, x i) / n ≤ 2 := by
  let h : ℝ := (B - A) / 2
  let m : ℝ := (A + B) / 2
  let t : Fin n → ℝ := fun i ↦ (x i - m) / h
  have hh : 0 < h := by dsimp [h]; linarith
  have ht : ∀ i, |t i| ≤ 1 := by
    intro i
    rw [abs_le]
    have hi := hx i
    dsimp [t, m, h]
    constructor
    · rw [le_div_iff₀ (by linarith)]
      linarith [hi.1, hi.2]
    · rw [div_le_iff₀ (by linarith)]
      linarith [hi.1, hi.2]
  have hfac (z : ℂ) (i : Fin n) :
      h * |z.re - t i| = |m + h * z.re - x i| := by
    calc
      h * |z.re - t i| = |h| * |z.re - t i| := by rw [abs_of_pos hh]
      _ = |h * (z.re - t i)| := (abs_mul _ _).symm
      _ = |m + h * z.re - x i| := by
        congr 1
        dsimp [t]
        field_simp [hh.ne']
        ring
  have hcircle : ∀ z ∈ sphere (0 : ℂ) 1,
      h ^ n * ∏ i, |z.re - t i| ≤ 1 := by
    intro z hz
    have hz_norm : ‖z‖ = 1 := by simpa [mem_sphere_iff_norm] using hz
    have hz_re : |z.re| ≤ 1 := by simpa [hz_norm] using Complex.abs_re_le_norm z
    have hy : m + h * z.re ∈ Icc A B := by
      rw [abs_le] at hz_re
      dsimp [m, h]
      constructor <;> nlinarith
    calc
      h ^ n * ∏ i, |z.re - t i| = ∏ i, (h * |z.re - t i|) := by
        rw [Finset.prod_mul_distrib]
        simp
      _ = ∏ i, |m + h * z.re - x i| := by
        apply Finset.prod_congr rfl
        intro i hi
        exact hfac z i
      _ ≤ 1 := hbound _ hy
  have hJ := weighted_jensen_real hn hh t ht hcircle
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have havg : (∑ i, t i) / (n : ℝ) = ((∑ i, x i) / (n : ℝ) - m) / h := by
    dsimp [t]
    rw [← Finset.sum_div]
    field_simp
    simp [Finset.sum_sub_distrib]
    ring
  rw [havg] at hJ
  have hdist : B - (∑ i, x i) / (n : ℝ) ≤ h * (1 - Real.log (h / 2)) := by
    have hBm : B = m + h := by dsimp [m, h]; ring
    rw [hBm]
    rw [le_div_iff₀ hh] at hJ
    nlinarith
  have hs : 0 < h / 2 := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hs
  calc
    B - (∑ i, x i) / (n : ℝ) ≤ h * (1 - Real.log (h / 2)) := hdist
    _ ≤ h * (1 - (1 - (h / 2)⁻¹)) := by gcongr
    _ = 2 := by field_simp; ring

end JensenWeight

end

open Metric Polynomial Set
open scoped BigOperators ComplexConjugate

/-- The mean of the complex roots, with multiplicity. -/
noncomputable def rootCentroid (f : ℂ[X]) : ℂ := f.roots.sum / (f.natDegree : ℂ)

/-- The real coordinate in direction `u`; the estimates use a unit vector. -/
def projection (u z : ℂ) : ℝ := (conj u * z).re

lemma continuous_projection (u : ℂ) : Continuous (projection u) :=
  Complex.continuous_re.comp (continuous_const.mul continuous_id)

lemma projection_sub_le_norm (u w r : ℂ) (hu : ‖u‖ = 1) :
    |projection u w - projection u r| ≤ ‖w - r‖ := by
  calc
    |projection u w - projection u r| = |(conj u * (w - r)).re| := by
      simp only [projection, mul_sub, Complex.sub_re]
    _ ≤ ‖conj u * (w - r)‖ := Complex.abs_re_le_norm _
    _ = ‖w - r‖ := by simp [hu]

lemma projection_rootCentroid (f : ℂ[X]) (u : ℂ) :
    (f.roots.map (projection u)).sum / (f.roots.card : ℝ) = projection u (rootCentroid f) := by
  let p : ℂ →+ ℝ :=
    { toFun := projection u
      map_zero' := by simp [projection]
      map_add' := by intro a b; simp [projection, mul_add] }
  have hs : (f.roots.map (projection u)).sum = projection u f.roots.sum :=
    (map_multiset_sum p f.roots).symm
  rw [hs, ← (IsAlgClosed.splits f).natDegree_eq_card_roots]
  simp only [projection, rootCentroid, mul_div_assoc']
  rw [show (f.natDegree : ℂ) = ((f.natDegree : ℝ) : ℂ) by norm_cast]
  rw [Complex.div_ofReal_re]

lemma fin_prod_multiset_occurrences {α β : Type*} [DecidableEq α] [CommMonoid β]
    (m : Multiset α) (g : α → β) :
    (∏ i : Fin (Fintype.card m), g (((Fintype.equivFin m).symm i : m) : α)) =
      (m.map g).prod := by
  calc
    _ = ∏ j : m, g (j : α) :=
      Fintype.prod_equiv (Fintype.equivFin m).symm _ _ (fun _ => rfl)
    _ = _ := by
      change ((Finset.univ : Finset m).val.map (fun j : m => g (j : α))).prod = _
      exact congrArg Multiset.prod (Multiset.map_univ m g)

lemma fin_sum_multiset_occurrences {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (m : Multiset α) (g : α → β) :
    (∑ i : Fin (Fintype.card m), g (((Fintype.equivFin m).symm i : m) : α)) =
      (m.map g).sum := by
  calc
    _ = ∑ j : m, g (j : α) :=
      Fintype.sum_equiv (Fintype.equivFin m).symm _ _ (fun _ => rfl)
    _ = _ := by
      change ((Finset.univ : Finset m).val.map (fun j : m => g (j : α))).sum = _
      exact congrArg Multiset.sum (Multiset.map_univ m g)

/-- The same interval estimate covers a singleton interval, in which every root equals `B`. -/
lemma endpoint_bound {n : ℕ} (hn : 0 < n) {A B : ℝ} (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Icc A B) (hp : ∀ y ∈ Icc A B, ∏ i, |y - x i| ≤ 1) :
    B - (∑ i, x i) / (n : ℝ) ≤ 2 := by
  by_cases hAB : A < B
  · exact JensenWeight.right_endpoint_sub_average_le_two hn hAB x hx hp
  · have heq (i) : x i = B := le_antisymm (hx i).2 ((le_of_not_gt hAB).trans (hx i).1)
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [heq, nsmul_eq_mul, hn']

/-- Projecting a connected closed sublevel set fills the interval between its sampled extrema. -/
lemma projection_sub_centroid_le_two (f : ℂ[X]) (hf : f.Monic) (hdeg : f.natDegree ≠ 0)
    (hE : IsConnected {w : ℂ | ‖f.eval w‖ ≤ 1}) {z : ℂ} (hz : ‖f.eval z‖ ≤ 1)
    (u : ℂ) (hu : ‖u‖ = 1) : projection u z - projection u (rootCentroid f) ≤ 2 := by
  classical
  let e : Fin (Fintype.card f.roots) ≃ f.roots := (Fintype.equivFin f.roots).symm
  let x : Fin (Fintype.card f.roots) → ℝ := fun i ↦ projection u (e i : ℂ)
  let T := insert (projection u z) (Finset.univ.image x)
  have hzT : projection u z ∈ T := Finset.mem_insert_self _ _
  have hT : T.Nonempty := ⟨_, hzT⟩
  have hxT (i) : x i ∈ T := Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (Finset.mem_univ i))
  have hT_image (t) (ht : t ∈ T) : t ∈ projection u '' {w : ℂ | ‖f.eval w‖ ≤ 1} := by
    rcases Finset.mem_insert.mp ht with h | h
    · exact ⟨z, hz, h.symm⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      have hr : f.eval (e i : ℂ) = 0 :=
        (Polynomial.mem_roots hf.ne_zero).mp (Multiset.coe_mem (x := e i))
      exact ⟨(e i : ℂ), by simp [hr], rfl⟩
  let A := T.min' hT
  let B := T.max' hT
  have hIcc := (hE.image _ (continuous_projection u).continuousOn).Icc_subset
    (hT_image A (Finset.min'_mem T hT)) (hT_image B (Finset.max'_mem T hT))
  have hx (i) : x i ∈ Icc A B := ⟨T.min'_le _ (hxT i), T.le_max' _ (hxT i)⟩
  have hp (y) (hy : y ∈ Icc A B) : ∏ i, |y - x i| ≤ 1 := by
    obtain ⟨w, hw, rfl⟩ := hIcc hy
    calc
      ∏ i, |projection u w - x i| ≤ ∏ i, ‖w - (e i : ℂ)‖ :=
        Finset.prod_le_prod (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ projection_sub_le_norm _ _ _ hu)
      _ = ‖∏ i, (w - (e i : ℂ))‖ := (norm_prod _ _).symm
      _ = ‖f.eval w‖ := by
        rw [(IsAlgClosed.splits f).eval_eq_prod_roots_of_monic hf w]
        exact congrArg norm (fin_prod_multiset_occurrences f.roots (fun r ↦ w - r))
      _ ≤ 1 := hw
  have hn : 0 < Fintype.card f.roots := by
    simpa using (show 0 < f.roots.card by
      rw [← (IsAlgClosed.splits f).natDegree_eq_card_roots]
      exact Nat.pos_of_ne_zero hdeg)
  have hmean : (∑ i, x i) / (Fintype.card f.roots : ℝ) = projection u (rootCentroid f) := by
    have hs : (∑ i, x i) = (f.roots.map (projection u)).sum :=
      fin_sum_multiset_occurrences f.roots (projection u)
    rw [hs]
    simpa using projection_rootCentroid f u
  have hend := endpoint_bound hn x hx hp
  rw [hmean] at hend
  exact (sub_le_sub_right (T.le_max' _ hzT) _).trans hend

/-- The entire closed sublevel set lies in the closed disk about the root centroid. -/
theorem centroid_enclosure (f : ℂ[X]) (hf : f.Monic) (hdeg : f.natDegree ≠ 0)
    (hE : IsConnected {w : ℂ | ‖f.eval w‖ ≤ 1}) :
    {w : ℂ | ‖f.eval w‖ ≤ 1} ⊆ Metric.closedBall (rootCentroid f) 2 := by
  intro z hz
  by_cases hzc : z = rootCentroid f
  · simp [hzc]
  · let d : ℂ := z - rootCentroid f
    have hd : d ≠ 0 := by simpa [d, sub_ne_zero] using hzc
    have hdnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
    let u : ℂ := d / (‖d‖ : ℂ)
    have hu : ‖u‖ = 1 := by
      simp [u, hdnorm.ne']
    have hproj : projection u z - projection u (rootCentroid f) = ‖d‖ := by
      rw [show projection u z - projection u (rootCentroid f) =
          (conj u * d).re by simp [projection, d, mul_sub]]
      dsimp [u]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
        sub_neg_eq_add]
      have hre : (d / (‖d‖ : ℂ)).re = d.re / ‖d‖ := by
        exact Complex.div_ofReal_re d ‖d‖
      have him : (d / (‖d‖ : ℂ)).im = d.im / ‖d‖ := by
        exact Complex.div_ofReal_im d ‖d‖
      rw [hre, him]
      have hs : d.re * d.re + d.im * d.im = ‖d‖ ^ 2 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      field_simp [hdnorm.ne']
      nlinarith
    have hle := projection_sub_centroid_le_two f hf hdeg hE hz u hu
    rw [hproj] at hle
    simpa [mem_closedBall, dist_eq_norm, d] using hle

end PommerenkeRootEnclosure

theorem Erdos509RootCopy.root_solution : type_of% @Erdos509.erdos_509.variants.Pommerenke_connected := by
  intro f hf hdeg hE
  refine ⟨Unit, ⟨{
    C := fun _ ↦ PommerenkeRootEnclosure.rootCentroid f
    R := fun _ ↦ 2
    h_cover := ?_
    h_summable := (hasSum_fintype _).summable
    h_bdd := ?_
    h_pos := fun _ ↦ by norm_num }⟩⟩
  · intro z hz
    exact Set.mem_iUnion.mpr ⟨(), PommerenkeRootEnclosure.centroid_enclosure f hf hdeg hE hz⟩
  · simp [tsum_fintype]

-- ============================================================================================
-- Case 2: all roots within `√3` of the root centroid (merged as `Erdos509.erdos_509.R1.H2`,
-- copied from `proofs/Erdos509.erdos_509.R1.H2.lean`).
-- ============================================================================================

/-
Proof of `Erdos509.erdos_509.R1.H2`: if every root of a monic nonconstant complex polynomial `f`
lies within distance `√3` of the root centroid `c`, then `{z : ℂ | ‖f.eval z‖ ≤ 1}` is contained in
the single closed disc `Metric.closedBall c 2` of radius `2`.

The inclusion follows directly from concavity of `Real.log` on `(0, ∞)` applied to `2 - x` on
`[-√3, √3]`, using `(2 + √3)(2 - √3) = 1` and the zero-sum property of the rotated real parts of
`a - c` over the roots `a` of `f`.
-/

namespace OMA.Erdos509_R1_H2

open Polynomial

private lemma log_multiset_prod {s : Multiset ℝ} (hs : ∀ x ∈ s, x ≠ 0) :
    Real.log s.prod = (s.map Real.log).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (by simp)
    have hs' : ∀ x ∈ s, x ≠ 0 := fun x hx => hs x (by simp [hx])
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => hs' 0 h0 rfl)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, Real.log_mul ha hprod, ih hs']

private lemma multiset_sum_lt_sum {α : Type*} {s : Multiset α} (hne : s ≠ 0)
    (f g : α → ℝ) (h : ∀ a ∈ s, f a < g a) :
    (s.map f).sum < (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    have ha : f a < g a := h a (by simp)
    by_cases hs0 : s = 0
    · subst hs0; simp [ha]
    · exact add_lt_add ha (ih hs0 fun b hb => h b (by simp [hb]))

private lemma log_two_sub_ge {x : ℝ} (hx : |x| ≤ Real.sqrt 3) :
    -(Real.log (2 + Real.sqrt 3) / Real.sqrt 3) * x ≤ Real.log (2 - x) := by
  set s := Real.sqrt 3
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_lt2 : s < 2 := by nlinarith
  have hx_lo : -s ≤ x := (abs_le.mp hx).1
  have hx_hi : x ≤ s := (abs_le.mp hx).2
  set t := (x + s) / (2 * s)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hcomb : (1 - t) * (2 + s) + t * (2 - s) = 2 - x := by
    dsimp [t]
    field_simp [hs_pos.ne']
    ring
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr (show 0 < 2 + s by linarith))
    (Set.mem_Ioi.mpr (show 0 < 2 - s by linarith)) ht1 ht0 (by ring)
  simp only [smul_eq_mul] at hconc
  rw [hcomb] at hconc
  have hinv : 2 - s = (2 + s)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    nlinarith [hs_sq]
  rw [hinv, Real.log_inv] at hconc
  have hlin : (1 - t) * Real.log (2 + s) + t * -Real.log (2 + s) =
      -(Real.log (2 + s) / s) * x := by
    dsimp [t]
    field_simp [hs_pos.ne']
    ring
  linarith

private lemma subset_closedBall_two (f : ℂ[X]) (hf : f.Monic) (hdeg : f.natDegree ≠ 0)
    (hroots : ∀ a ∈ f.roots, ‖a - f.roots.sum / (f.natDegree : ℂ)‖ ≤ Real.sqrt 3) :
    {z : ℂ | ‖f.eval z‖ ≤ 1} ⊆ Metric.closedBall (f.roots.sum / (f.natDegree : ℂ)) 2 := by
  set n := f.natDegree
  set c := f.roots.sum / (n : ℂ)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hdeg
  have hcard : f.roots.card = n := (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
  have hroots_ne : f.roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  have hf_eq : f = (f.roots.map fun a => X - C a).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf hcard).symm
  intro z hz
  change ‖f.eval z‖ ≤ 1 at hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra hgt
  push Not at hgt
  set R := ‖z - c‖
  have hR_pos : 0 < R := by linarith
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  set u : ℂ := (z - c) / (R : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, div_self hR_pos.ne']
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu_norm
    norm_num at hu_norm
  have hzc : z - c = (R : ℂ) * u := by
    dsimp [u]
    exact (mul_div_cancel₀ (z - c) hR_ne).symm
  let x : ℂ → ℝ := fun a => ((a - c) / u).re
  set k : ℝ := Real.log (2 + Real.sqrt 3) / Real.sqrt 3
  have hs_lt2 : Real.sqrt 3 < 2 := by
    have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hterm : ∀ a ∈ f.roots, 0 < ‖z - a‖ ∧ -k * x a < Real.log ‖z - a‖ := by
    intro a ha
    have hxa_abs : |x a| ≤ Real.sqrt 3 := by
      calc
        |x a| ≤ ‖(a - c) / u‖ := Complex.abs_re_le_norm _
        _ = ‖a - c‖ / ‖u‖ := norm_div _ _
        _ = ‖a - c‖ := by rw [hu_norm, div_one]
        _ ≤ Real.sqrt 3 := hroots a ha
    have h2x_pos : 0 < 2 - x a := by
      have := (abs_le.mp hxa_abs).2
      linarith
    have hza_eq : z - a = u * ((R : ℂ) - (a - c) / u) := by
      rw [mul_sub, mul_comm u (R : ℂ), ← hzc, mul_div_cancel₀ _ hu_ne]
      ring
    have hza_ge : R - x a ≤ ‖z - a‖ := by
      rw [hza_eq, norm_mul, hu_norm, one_mul]
      have hre : ((R : ℂ) - (a - c) / u).re = R - x a := by
        simp [x]
      rw [← hre]
      exact Complex.re_le_norm _
    have hza_gt : 2 - x a < ‖z - a‖ := by linarith
    refine ⟨by linarith, ?_⟩
    exact (log_two_sub_ge hxa_abs).trans_lt (Real.log_lt_log h2x_pos hza_gt)
  have hsum_lt : (f.roots.map fun a => -k * x a).sum <
      (f.roots.map fun a => Real.log ‖z - a‖).sum :=
    multiset_sum_lt_sum hroots_ne _ _ fun a ha => (hterm a ha).2
  have hsum_x : (f.roots.map x).sum = 0 := by
    have h1 : (f.roots.map fun a => (a - c) / u).sum = 0 := by
      have hdiv : (f.roots.map fun a => (a - c) / u).sum =
          (f.roots.map fun a => a - c).sum / u := by
        simp [div_eq_mul_inv, Multiset.sum_map_mul_right]
      rw [hdiv]
      have hsub : (f.roots.map fun a => a - c).sum = f.roots.sum - (f.roots.card : ℂ) * c := by
        induction f.roots using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
            Nat.cast_one]
          rw [ih]
          ring
      rw [hsub, hcard]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg
      dsimp [c]
      rw [mul_div_cancel₀ _ hn_ne, sub_self, zero_div]
    have hre := congrArg Complex.re h1
    rw [Complex.zero_re] at hre
    have hmap : ((f.roots.map fun a => (a - c) / u).sum).re = (f.roots.map x).sum := by
      simpa [x, Multiset.map_map] using
        (AddMonoidHom.map_multiset_sum Complex.reAddGroupHom (f.roots.map fun a => (a - c) / u))
    linarith
  have hlhs : (f.roots.map fun a => -k * x a).sum = 0 := by
    have hmul : (f.roots.map fun a => -k * x a).sum = -k * (f.roots.map x).sum := by
      simp [Multiset.sum_map_mul_left]
    rw [hmul, hsum_x, mul_zero]
  have hnorm_mprod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]
  have hnorm_eval : ‖f.eval z‖ = (f.roots.map fun a => ‖z - a‖).prod := by
    conv_lhs => rw [hf_eq]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    have hev : (f.roots.map (Polynomial.eval z ∘ fun a => X - C a)) =
        f.roots.map fun a => z - a := by
      congr 1; ext a; simp
    rw [hev, hnorm_mprod, Multiset.map_map]
    rfl
  have hpos_eval : 0 < ‖f.eval z‖ := by
    rw [hnorm_eval]
    exact Multiset.prod_pos fun r hr => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hr
      exact (hterm a ha).1
  have hrhs : Real.log ‖f.eval z‖ = (f.roots.map fun a => Real.log ‖z - a‖).sum := by
    rw [hnorm_eval, log_multiset_prod]
    · rw [Multiset.map_map]; rfl
    · intro r hr
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hr
      exact (hterm a ha).1.ne'
  have hlog_pos : 0 < Real.log ‖f.eval z‖ := by linarith
  have hlog_le : Real.log ‖f.eval z‖ ≤ 0 := by
    simpa [Real.log_one] using Real.log_le_log hpos_eval hz
  linarith

theorem main_H2 : ∀ f : ℂ[X], f.Monic → f.natDegree ≠ 0 →
    (∀ a ∈ f.roots, ‖a - f.roots.sum / (f.natDegree : ℂ)‖ ≤ Real.sqrt 3) →
    (∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖f.eval z‖ ≤ 1} 2 ι)) := by
  intro f hf hdeg hroots
  refine ⟨PUnit, ⟨{
    C := fun _ => f.roots.sum / (f.natDegree : ℂ)
    R := fun _ => 2
    h_cover := fun z hz => by
      simp only [Set.iUnion_const]
      exact subset_closedBall_two f hf hdeg hroots hz
    h_summable := (hasSum_fintype _).summable
    h_bdd := by simp
    h_pos := fun _ => by norm_num
  }⟩⟩

end OMA.Erdos509_R1_H2

-- ============================================================================================
-- Case 3: the spread case (copied from `proofs/Erdos509.erdos_509.variants.spread_cover.lean`).
-- ============================================================================================

/-
# Erdős 509: the spread-case cover

For a monic `f` of degree `n ≥ 3` whose roots are pairwise at distance at least
`SpreadDelta n = 6/5 + (n/2)^(1/(n-1))` — which is `< 5/2` for every `n ≥ 3` — the lemniscate
`{z | ‖f z‖ ≤ 1}` is covered by the `n` closed discs of radius `2/n` around the roots, so the radii
sum to exactly `2`.

Proof. `‖f z‖ = ∏_{a ∈ roots} ‖z - a‖`. Let `a₀` be a nearest root and `t = ‖z - a₀‖`.
Every factor is `≥ t`, so `‖f z‖ ≥ t^n`; and every other factor is `≥ SpreadDelta n - t`, so
`‖f z‖ ≥ t * (SpreadDelta n - t)^(n-1)`.
* If `t ≥ 6/5` then `‖f z‖ ≥ t^n ≥ (6/5)^n > 1`.
* If `t < 6/5` then `SpreadDelta n - t > (n/2)^(1/(n-1))`, so the `n-1` remaining factors have
  product `≥ ((n/2)^(1/(n-1)))^(n-1) = n/2` and `‖f z‖ > (2/n) * (n/2) = 1`.
Either way `‖z - a₀‖ ≤ 2/n`.
-/


open Polynomial

namespace OMA.Lead5Spread

/-- A finite family of closed discs of radii summing to at most `2` covers `S`. Copied from the
merged reduction `Erdos509.erdos_509.R2` (`proofs`-side lemma `finite_cover`). -/
lemma finite_cover' (S : Set ℂ) (ι : Type) [Fintype ι] (c : ι → ℂ) (r : ι → ℝ)
    (hpos : ∀ i, 0 < r i) (hsum : ∑ i, r i ≤ 2)
    (hcover : ∀ z ∈ S, ∃ i, ‖z - c i‖ ≤ r i) :
    ∃ κ : Type, Nonempty (Erdos509.BoundedDiscCover S 2 κ) := by
  refine ⟨ι, ⟨⟨c, r, ?_, (hasSum_fintype r).summable, ?_, hpos⟩⟩⟩
  · intro z hz
    obtain ⟨i, hi⟩ := hcover z hz
    exact Set.mem_iUnion.mpr ⟨i, by simpa [Metric.mem_closedBall, dist_eq_norm] using hi⟩
  · simpa [tsum_fintype] using hsum

private lemma norm_multiset_prod_eq (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

/-- For a monic complex polynomial, the modulus of the value at `z` is the product of the
distances to the roots. -/
theorem norm_eval_eq_prod_roots (p : ℂ[X]) (hp : p.Monic) (z : ℂ) :
    ‖p.eval z‖ = (p.roots.map fun a => ‖z - a‖).prod := by
  have hcard : p.roots.card = p.natDegree := (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  have hp_eq : p = (p.roots.map fun a => X - C a).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hcard).symm
  conv_lhs => rw [hp_eq]
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  have hev : (p.roots.map (Polynomial.eval z ∘ fun a => X - C a)) =
      p.roots.map fun a => z - a := by
    congr 1; ext a; simp
  rw [hev, norm_multiset_prod_eq, Multiset.map_map]
  rfl

private lemma multiset_pow_le_prod {s : Multiset ℂ} {c : ℝ} (hc : 0 ≤ c) (g : ℂ → ℝ)
    (h : ∀ a ∈ s, c ≤ g a) : c ^ s.card ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
      (pow_nonneg hc _) (hc.trans (h a (by simp)))

/-- The separation threshold of the spread case: `6/5 + (n/2)^(1/(n-1))`. It is `< 5/2` for every
`n ≥ 3` and tends to `6/5 + 1 = 11/5` as `n → ∞`. -/
noncomputable def SpreadDelta (n : ℕ) : ℝ :=
  6 / 5 + ((n : ℝ) / 2) ^ (1 / ((n : ℝ) - 1))

/-- The roots are pairwise distinct and pairwise at distance at least `SpreadDelta n`. The `Nodup`
clause matters: a repeated root makes the lemniscate component around it fatter than `2/n`, so such
`f` belongs to the open core, not to the spread case. -/
def Spread (f : ℂ[X]) : Prop :=
  f.roots.Nodup ∧ ∀ a ∈ f.roots, ∀ b ∈ f.roots, a ≠ b → SpreadDelta f.natDegree ≤ ‖a - b‖

theorem spread_cover (f : ℂ[X]) (hf : f.Monic) (hdeg : 3 ≤ f.natDegree)
    (hsp : Spread f) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖f.eval z‖ ≤ 1} 2 ι) := by
  classical
  obtain ⟨hnd, hsep⟩ := hsp
  set n := f.natDegree with hn_def
  have hn3 : 3 ≤ n := hdeg
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hcard : f.roots.card = n := (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
  have hbase : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  -- the exponent identity `((n/2)^(1/(n-1)))^(n-1) = n/2`
  have hcast : (((n - 1 : ℕ)) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  have hexp : (1 / ((n : ℝ) - 1)) * (((n - 1 : ℕ)) : ℝ) = 1 := by
    rw [hcast]; field_simp
  have hcpow : (((n : ℝ) / 2) ^ (1 / ((n : ℝ) - 1))) ^ (n - 1 : ℕ) = (n : ℝ) / 2 := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hbase, hexp, Real.rpow_one]
  have hc_nonneg : (0 : ℝ) ≤ ((n : ℝ) / 2) ^ (1 / ((n : ℝ) - 1)) := Real.rpow_nonneg hbase _
  -- the root set is nonempty
  have hne : f.roots.toFinset.Nonempty := by
    have hpos : 0 < f.roots.card := by omega
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty, Multiset.toFinset_eq_empty] at h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  refine finite_cover' {z : ℂ | ‖f.eval z‖ ≤ 1} f.roots.toFinset
    (fun a => a.1) (fun _ => 2 / (n : ℝ)) (fun _ => by positivity) ?_ ?_
  · -- the radii sum to `card(roots) * (2/n) ≤ n * (2/n) = 2`
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hcard_le : ((f.roots.toFinset.card : ℕ) : ℝ) ≤ (n : ℝ) := by
      have h1 : f.roots.toFinset.card ≤ n := by
        rw [← hcard]; exact Multiset.toFinset_card_le (m := f.roots)
      exact_mod_cast h1
    have hnn : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
    have hn2 : (n : ℝ) * (2 / (n : ℝ)) = 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hcard_le hnn]
  · -- every lemniscate point is within `2/n` of some root
    intro z hz
    have hz' : ‖f.eval z‖ ≤ 1 := hz
    obtain ⟨a₀, ha₀_mem, ha₀_min⟩ :=
      Finset.exists_min_image f.roots.toFinset (fun a => ‖z - a‖) hne
    have ha₀_roots : a₀ ∈ f.roots := Multiset.mem_toFinset.mp ha₀_mem
    refine ⟨⟨a₀, ha₀_mem⟩, ?_⟩
    show ‖z - a₀‖ ≤ 2 / (n : ℝ)
    by_contra hlt
    push_neg at hlt
    set t := ‖z - a₀‖ with ht_def
    have ht_pos : 0 < t := lt_trans (by positivity) hlt
    -- split `‖f z‖` into the `a₀` factor and the rest
    have hsplit : ‖f.eval z‖ =
        t * ((f.roots.erase a₀).map fun b => ‖z - b‖).prod := by
      rw [norm_eval_eq_prod_roots f hf z,
        ← Multiset.prod_map_erase (f := fun b : ℂ => ‖z - b‖) (m := f.roots) (a := a₀) ha₀_roots]
    -- `‖f z‖ ≥ t^n`
    have hpow_t : t ^ n ≤ ‖f.eval z‖ := by
      rw [norm_eval_eq_prod_roots f hf z, ← hcard]
      exact multiset_pow_le_prod (norm_nonneg _) (fun a => ‖z - a‖) fun a ha =>
        ha₀_min a (Multiset.mem_toFinset.mpr ha)
    have herase_card : (f.roots.erase a₀).card = n - 1 := by
      have h := Multiset.card_erase_of_mem ha₀_roots
      rw [hcard] at h
      omega
    have hD : SpreadDelta n = 6 / 5 + ((n : ℝ) / 2) ^ (1 / ((n : ℝ) - 1)) := rfl
    by_cases hbig : (6 / 5 : ℝ) ≤ t
    · -- case `t ≥ 6/5`: `‖f z‖ ≥ t^n ≥ (6/5)^n > 1`
      have hmono : (6 / 5 : ℝ) ^ n ≤ t ^ n :=
        pow_le_pow_left₀ (by norm_num) hbig n
      have hgt : (1 : ℝ) < (6 / 5 : ℝ) ^ n := by
        have h3 : (6 / 5 : ℝ) ^ 3 ≤ (6 / 5 : ℝ) ^ n :=
          pow_le_pow_right₀ (by norm_num) hn3
        have h33 : (6 / 5 : ℝ) ^ 3 = 216 / 125 := by norm_num
        linarith
      have : (1 : ℝ) < ‖f.eval z‖ := lt_of_lt_of_le hgt (le_trans hmono hpow_t)
      linarith
    · push Not at hbig
      -- case `t < 6/5`: the erased product is at least `n/2`
      have hfac : ∀ b ∈ f.roots.erase a₀, ((n : ℝ) / 2) ^ (1 / ((n : ℝ) - 1)) ≤ ‖z - b‖ := by
        intro b hb
        have hb_mem : b ∈ f.roots := Multiset.mem_of_mem_erase hb
        have hcnt : Multiset.count a₀ f.roots = 1 := Multiset.count_eq_one_of_mem hnd ha₀_roots
        have hne' : b ≠ a₀ := by
          intro h
          have h1 : 0 < Multiset.count b (f.roots.erase a₀) := Multiset.count_pos.mpr hb
          rw [h, Multiset.count_erase_self, hcnt] at h1
          omega
        have hsep' : SpreadDelta n ≤ ‖a₀ - b‖ := hsep a₀ ha₀_roots b hb_mem (Ne.symm hne')
        have htri : ‖a₀ - b‖ ≤ ‖a₀ - z‖ + ‖z - b‖ := norm_sub_le_norm_sub_add_norm_sub a₀ z b
        rw [norm_sub_rev a₀ z] at htri
        rw [hD] at hsep'
        linarith
      have herase : (n : ℝ) / 2 ≤ ((f.roots.erase a₀).map fun b => ‖z - b‖).prod := by
        have h := multiset_pow_le_prod hc_nonneg (fun b => ‖z - b‖) hfac
        rw [herase_card, hcpow] at h
        exact h
      have hmul1 : (1 : ℝ) < t * ((n : ℝ) / 2) := by
        have h2 : (2 / (n : ℝ)) * ((n : ℝ) / 2) = 1 := by
          field_simp
        rw [← h2]
        exact mul_lt_mul_of_pos_right hlt (by positivity)
      have hmul2 : t * ((n : ℝ) / 2) ≤ t * ((f.roots.erase a₀).map fun b => ‖z - b‖).prod :=
        mul_le_mul_of_nonneg_left herase ht_pos.le
      have hone : (1 : ℝ) < ‖f.eval z‖ := by
        rw [hsplit]
        linarith
      linarith

end OMA.Lead5Spread

/-- Step Erdos509.erdos_509.R3.H2: the connected, the `√3`-cluster and the spread case of the
radius-two disc cover, each supplied by the corresponding merged proof. -/
theorem OMA.solution : OMA.R_Erdos509_erdos_509_R3.H2 := by
  intro f hf hdeg h
  rcases h with hc | ht | ⟨hdeg3, hnd, hsep⟩
  · exact Erdos509RootCopy.root_solution f hf hdeg hc
  · exact OMA.Erdos509_R1_H2.main_H2 f hf hdeg ht
  · exact OMA.Lead5Spread.spread_cover f hf hdeg3 ⟨hnd, hsep⟩
