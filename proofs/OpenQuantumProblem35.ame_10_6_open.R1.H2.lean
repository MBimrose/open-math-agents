import OMAReductions.R_OpenQuantumProblem35_ame_10_6_open_R1
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
# H2 core: normalization from an anchored cut and the complementary cut

This file proves the two core lemmas needed for hypothesis `H2` of the reduction
`OpenQuantumProblem35.ame_10_6_open.R1` (general even-party perfect-tensor version,
Goyeneche et al. 2015; Helwig et al. 2012):

* `isNormalized_of_cut` (Task A1): if the canonical cut matrix `A_S` of a state `ψ` on `2 * k`
  parties satisfies `A_S * A_Sᴴ = maximallyMixed k d` for one `k`-element subset `S` (with `d ≠ 0`),
  then `ψ` is normalized, `‖ψ‖ = 1`.  The proof takes the diagonal of the matrix identity, which
  says that every row of the cut has squared norm `(d ^ k)⁻¹`, and sums over the `d ^ k` rows.

* `conjTranspose_mul_eq_maximallyMixed` (Task A2): for a square matrix `A` with
  `A * Aᴴ = maximallyMixed k d` (`d ≠ 0`), also `Aᴴ * A = maximallyMixed k d`.  This is the
  one-sided-inverse-is-two-sided statement for square matrices over a field, applied to the
  scaled matrix `d ^ k • A`.

The key structural input to A1 is that the canonical cut assembly
`cutConfig S hS hSc : Config k d × Config k d → Config (2 * k) d` is a bijection; this is
proved by exhibiting the explicit inverse `cutUnmap` and by a cardinality argument.

Everything is stated for the definitions of `FormalConjectures.OpenQuantumProblems.«35»`
(`Config`, `StateVector`, `IsNormalized`, `maximallyMixed`), so the results can be used directly
in the target file.  No `sorry`, axioms only `propext`, `Classical.choice`, `Quot.sound`.
-/


open scoped BigOperators

namespace OMA.H2Core

open OpenQuantumProblem35

variable {k d : ℕ}

/-! ## The canonical cut assembly and its bijectivity -/

/-- Assemble a configuration on `2 * k` parties out of the `S`-block `x` and the
`Sᶜ`-block `z`, both read in the canonical (`orderIsoOfFin`) order. -/
def cutConfig (S : Finset (Fin (2 * k))) (hS : S.card = k) (hSc : Sᶜ.card = k)
    (p : Config k d × Config k d) : Config (2 * k) d :=
  fun t =>
    if ht : t ∈ S then
      p.1 ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
    else
      p.2 ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩)

/-- The explicit inverse of `cutConfig`: read off the `S`-block and the `Sᶜ`-block. -/
def cutUnmap (S : Finset (Fin (2 * k))) (hS : S.card = k) (hSc : Sᶜ.card = k)
    (y : Config (2 * k) d) : Config k d × Config k d :=
  (fun i => y (S.orderIsoOfFin hS i), fun j => y (Sᶜ.orderIsoOfFin hSc j))

lemma cutUnmap_cutConfig (S : Finset (Fin (2 * k))) (hS : S.card = k) (hSc : Sᶜ.card = k) :
    Function.LeftInverse (cutUnmap (d := d) S hS hSc) (cutConfig (d := d) S hS hSc) := by
  rintro ⟨x, z⟩
  have hx : (fun i : Fin k => cutConfig S hS hSc (x, z) (S.orderIsoOfFin hS i)) = x := by
    funext i
    have hmem : ((((S.orderIsoOfFin hS) i : ↥S)) : Fin (2 * k)) ∈ S := ((S.orderIsoOfFin hS) i).2
    simp only [cutConfig]
    rw [dif_pos hmem]
    have hsub :
        (⟨(((S.orderIsoOfFin hS) i : ↥S) : Fin (2 * k)), hmem⟩ : ↥S) =
          (S.orderIsoOfFin hS) i := rfl
    rw [hsub]
    exact congrArg x ((S.orderIsoOfFin hS).symm_apply_apply i)
  have hz : (fun j : Fin k => cutConfig S hS hSc (x, z) (Sᶜ.orderIsoOfFin hSc j)) = z := by
    funext j
    have hnot : ((((Sᶜ.orderIsoOfFin hSc) j : ↥(Sᶜ))) : Fin (2 * k)) ∉ S :=
      Finset.mem_compl.mp ((Sᶜ.orderIsoOfFin hSc) j).2
    simp only [cutConfig]
    rw [dif_neg hnot]
    have hsub :
        (⟨(((Sᶜ.orderIsoOfFin hSc) j : ↥(Sᶜ)) : Fin (2 * k)), by simpa using hnot⟩ : ↥(Sᶜ)) =
          (Sᶜ.orderIsoOfFin hSc) j := rfl
    rw [hsub]
    exact congrArg z ((Sᶜ.orderIsoOfFin hSc).symm_apply_apply j)
  simp only [cutUnmap]
  rw [hx, hz]

lemma cutConfig_cutUnmap (S : Finset (Fin (2 * k))) (hS : S.card = k) (hSc : Sᶜ.card = k) :
    Function.RightInverse (cutUnmap (d := d) S hS hSc) (cutConfig (d := d) S hS hSc) := by
  intro y
  funext t
  by_cases ht : t ∈ S
  · simp only [cutConfig, cutUnmap, ht, dif_pos]
    exact congrArg y (congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨t, ht⟩))
  · simp only [cutConfig, cutUnmap, ht, dif_neg, not_false_eq_true]
    exact congrArg y (congrArg Subtype.val ((Sᶜ.orderIsoOfFin hSc).apply_symm_apply ⟨t, by simpa using ht⟩))

/-- The canonical cut assembly is injective (it has the explicit left inverse `cutUnmap`). -/
lemma cutConfig_injective (S : Finset (Fin (2 * k))) (hS : S.card = k) (hSc : Sᶜ.card = k) :
    Function.Injective (cutConfig (d := d) S hS hSc) :=
  (cutUnmap_cutConfig S hS hSc).injective

/-- The domain and codomain of the cut assembly have the same cardinality. -/
lemma card_cut_domain (k d : ℕ) :
    Fintype.card (Config k d × Config k d) = Fintype.card (Config (2 * k) d) := by
  simp only [card_config, Fintype.card_prod]
  rw [← pow_add, show k + k = 2 * k by omega]

/-- The canonical cut assembly as an equivalence. -/
noncomputable def cutEquiv (S : Finset (Fin (2 * k))) (hS : S.card = k) (hSc : Sᶜ.card = k) :
    Config k d × Config k d ≃ Config (2 * k) d :=
  Equiv.ofBijective (cutConfig S hS hSc)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨cutConfig_injective S hS hSc, card_cut_domain k d⟩)

@[simp]
lemma cutEquiv_apply (S : Finset (Fin (2 * k))) (hS : S.card = k) (hSc : Sᶜ.card = k)
    (p : Config k d × Config k d) :
    cutEquiv S hS hSc p = cutConfig S hS hSc p := rfl

/-! ## The cut matrix of a state -/

/-- The canonical cut (reshaping) matrix of a `2 * k`-party state across the cut `S | Sᶜ`. -/
noncomputable def cutMatrix (ψ : StateVector (2 * k) d) (S : Finset (Fin (2 * k)))
    (hS : S.card = k) (hSc : Sᶜ.card = k) : Matrix (Config k d) (Config k d) ℂ :=
  fun x z => ψ (cutConfig S hS hSc (x, z))

@[simp]
lemma cutMatrix_apply (ψ : StateVector (2 * k) d) (S : Finset (Fin (2 * k)))
    (hS : S.card = k) (hSc : Sᶜ.card = k) (x z : Config k d) :
    cutMatrix ψ S hS hSc x z = ψ (cutConfig S hS hSc (x, z)) := rfl

/-! ## Task A1: normalization from one anchored cut -/

/-- The squared norm of a state is the sum of the squared norms of the entries of any cut
matrix, because the cut assembly is a bijection. -/
lemma norm_sq_eq_sum_cut (ψ : StateVector (2 * k) d) (S : Finset (Fin (2 * k)))
    (hS : S.card = k) (hSc : Sᶜ.card = k) :
    ‖ψ‖ ^ 2 = ∑ x : Config k d, ∑ z : Config k d, ‖cutMatrix ψ S hS hSc x z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,
    ← Equiv.sum_comp (cutEquiv S hS hSc) (fun y : Config (2 * k) d => ‖ψ y‖ ^ 2)]
  exact Fintype.sum_prod_type (fun p : Config k d × Config k d =>
    ‖ψ (cutConfig S hS hSc p)‖ ^ 2)

/-- **Task A1.**  If one anchored `k | k` cut matrix of `ψ` is co-isometric onto
`maximallyMixed k d` (`A_S * A_Sᴴ = maximallyMixed k d`, `d ≠ 0`), then `ψ` is normalized. -/
theorem isNormalized_of_cut (hd : 1 ≤ d) (ψ : StateVector (2 * k) d)
    (S : Finset (Fin (2 * k))) (hS : S.card = k) (hSc : Sᶜ.card = k)
    (h : cutMatrix ψ S hS hSc * (cutMatrix ψ S hS hSc).conjTranspose = maximallyMixed k d) :
    IsNormalized ψ := by
  rw [isNormalized_iff_norm_sq_eq_one, norm_sq_eq_sum_cut ψ S hS hSc]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Config k d) : ℝ) := by
    rw [card_config]
    exact_mod_cast pow_pos (by omega : 0 < d) k
  have hcard_ne : ((Fintype.card (Config k d) : ℝ)) ≠ 0 := ne_of_gt hcard_pos
  have hdiag : ∀ x : Config k d,
      ∑ z : Config k d, ‖cutMatrix ψ S hS hSc x z‖ ^ 2 =
        ((Fintype.card (Config k d) : ℝ))⁻¹ := by
    intro x
    have hxx := congrFun (congrFun h x) x
    rw [Matrix.mul_apply] at hxx
    simp only [Matrix.conjTranspose_apply, maximallyMixed_apply] at hxx
    have hterm : ∀ z : Config k d,
        cutMatrix ψ S hS hSc x z * star (cutMatrix ψ S hS hSc x z) =
          ((‖cutMatrix ψ S hS hSc x z‖ ^ 2 : ℝ) : ℂ) := by
      intro z
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hsum : ((∑ z : Config k d, ‖cutMatrix ψ S hS hSc x z‖ ^ 2 : ℝ) : ℂ) =
        ((Fintype.card (Config k d) : ℂ))⁻¹ := by
      rw [Complex.ofReal_sum]
      calc ∑ z : Config k d, ((‖cutMatrix ψ S hS hSc x z‖ ^ 2 : ℝ) : ℂ)
          = ∑ z : Config k d,
              cutMatrix ψ S hS hSc x z * star (cutMatrix ψ S hS hSc x z) :=
            Finset.sum_congr rfl fun z _ => (hterm z).symm
        _ = ((Fintype.card (Config k d) : ℂ))⁻¹ := hxx
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_inv]
    exact hsum
  calc ∑ x : Config k d, ∑ z : Config k d, ‖cutMatrix ψ S hS hSc x z‖ ^ 2
      = ∑ _x : Config k d, ((Fintype.card (Config k d) : ℝ))⁻¹ :=
        Finset.sum_congr rfl fun x _ => hdiag x
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne]

/-- **Task A1, bridge form.**  Version taking the cut matrix as a separate matrix `A` together
with the identification `A = cutMatrix ψ S hS hSc`.  This is convenient for applying the result to
the hypothesis of `H2`, which spells the cut matrix out as an explicit lambda (definitionally
`cutMatrix`). -/
theorem isNormalized_of_cut_eq (hd : 1 ≤ d) (ψ : StateVector (2 * k) d)
    (S : Finset (Fin (2 * k))) (hS : S.card = k) (hSc : Sᶜ.card = k)
    (A : Matrix (Config k d) (Config k d) ℂ)
    (hA : A = cutMatrix ψ S hS hSc)
    (h : A * A.conjTranspose = maximallyMixed k d) : IsNormalized ψ := by
  rw [hA] at h
  exact isNormalized_of_cut hd ψ S hS hSc h

/-! ## Task A2: one-sided inverse implies the complementary cut identity -/

/-- **Task A2.**  For a square matrix over `ℂ`, `A * Aᴴ = maximallyMixed k d` already implies the
complementary (transposed) cut identity `Aᴴ * A = maximallyMixed k d`. -/
theorem conjTranspose_mul_eq_maximallyMixed (hd : 1 ≤ d)
    (A : Matrix (Config k d) (Config k d) ℂ)
    (h : A * A.conjTranspose = maximallyMixed k d) :
    A.conjTranspose * A = maximallyMixed k d := by
  have hcard : ((Fintype.card (Config k d) : ℂ)) ≠ 0 := by
    have hp : (0 : ℝ) < (Fintype.card (Config k d) : ℝ) := by
      rw [card_config]
      exact_mod_cast pow_pos (by omega : 0 < d) k
    exact_mod_cast ne_of_gt hp
  set c : ℂ := ((Fintype.card (Config k d) : ℂ))⁻¹ with hcdef
  have hc0 : c ≠ 0 := by
    rw [hcdef]
    exact inv_ne_zero hcard
  have hm : maximallyMixed k d = c • (1 : Matrix (Config k d) (Config k d) ℂ) := by
    rw [maximallyMixed, hcdef]
  have h1 : A * (c⁻¹ • A.conjTranspose) = 1 := by
    rw [Matrix.mul_smul, h, hm, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have h2 : (c⁻¹ • A.conjTranspose) * A = 1 := mul_eq_one_comm.mp h1
  have h3 : A.conjTranspose * A = c • (1 : Matrix (Config k d) (Config k d) ℂ) := by
    have h4 : c • ((c⁻¹ • A.conjTranspose) * A) =
        c • (1 : Matrix (Config k d) (Config k d) ℂ) := by rw [h2]
    rwa [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc0, one_smul] at h4
  rw [hm]
  exact h3

end OMA.H2Core

/-
Reduction OpenQuantumProblem35 (H2), part B: permutation and cut reindexing.

This file isolates the "permutation / cut reindexing" half of
`OpenQuantumProblem35.ame_10_6_open.R1.H2`: for an even number `2 * k` of parties and a
`k`-element cut `S : Finset (Fin (2 * k))`, the first `k`-party reduced density matrix of
`permuteState π ψ` is, up to the canonical row reindexing coming from `S`, exactly the
Gram matrix `A_S * A_Sᴴ` of the "cut matrix" `A_S` whose entries are the amplitudes of `ψ`
on the canonical configuration determined by `S`.

Nothing here is proved about the existence of AME states; this is pure linear algebra of
the reduction. The generic compiled helpers of
`OMAReductions.R_OpenQuantumProblem35_ame_11_3_open_R1` (credit @tongenspace) are reproduced
here as inlined copies, not imported by qualified name (a step submission may import only its
own reduction and Mathlib):

* `permuteConfig_bijective`   (permutation invariance of the configuration sum),
* `exists_canonical_perm`     (existence of the canonical cut permutation),
* `hasMaximallyMixed_of_same_cut` (transport between permutations with the same cut).

See the section "Inlined generic permutation helpers" below for the copies themselves.

The main statements are

* `reducedDensityFirst_permuteState_eq_sum_cutConfig` : the entrywise canonical reindexing
  identity for the reduced density matrix of a permuted state;
* `reducedDensityFirst_permuteState_eq_cutMatrix_mul_conjTranspose` : the same identity in
  matrix form, `reducedDensityFirst k _ (permuteState π ψ) = A_S * A_Sᴴ`;
* `hasMaximallyMixedFirstReduction_of_cutMatrix` : the anchored-cut hypothesis
  `A_S * A_Sᴴ = maximallyMixed k d` implies maximal mixing of the first `k` parties of
  `permuteState π ψ`;
* `hasMaximallyMixedFirstReduction_of_cut_eq` : the same conclusion for *any* permutation
  whose left-half cut is `S`.
-/

/-!
# H2: permutation and cut reindexing

Standalone compilable lemmas reducing the first-`k`-party maximal-mixing property of a
permuted `2 * k`-party state to the Gram-matrix identity for its cut matrix. See the file
header for the list of main statements and the reused `ame_11_3` helpers.
-/

namespace OMA.H2Cuts

open scoped BigOperators
open OpenQuantumProblem35

variable {k d : ℕ}

/-- The complement of a `k`-element subset of `Fin (2 * k)` has `2 * k - k` elements. -/
lemma card_compl_cut (S : Finset (Fin (2 * k))) (hS : S.card = k) :
    Sᶜ.card = 2 * k - k := by
  have hc := Finset.card_compl S
  simp only [Fintype.card_fin] at hc
  omega

/-- The canonical computational-basis configuration attached to the cut `S`: the party `t`
carries the `S`-rank of `t` read off `x` when `t ∈ S`, and the complement rank of `t` read
off `z` when `t ∉ S`. This is the row reindexing appearing in the `ame_11_3` main lemma. -/
noncomputable def cutConfig (S : Finset (Fin (2 * k))) (hS : S.card = k)
    (x : Config k d) (z : Config (2 * k - k) d) : Config (2 * k) d :=
  fun t =>
    if ht : t ∈ S then
      x ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
    else
      z ((Sᶜ.orderIsoOfFin (card_compl_cut S hS)).symm ⟨t, by simpa using ht⟩)


/-! ## Inlined generic permutation helpers

The following three generic lemmas are copied (with thanks to @tongenspace) from the
merged reduction `OMAReductions.R_OpenQuantumProblem35_ame_11_3_open_R1`, because a step
submission may import only its own reduction and Mathlib. -/

lemma permuteConfig_bijective {n d : ℕ} (π : Equiv.Perm (Fin n)) :
    Function.Bijective (permuteConfig (n := n) (d := d) π) := by
  refine ⟨?_, ?_⟩
  · intro x y h
    funext i
    have hi := congrFun h (π.symm i)
    simpa [permuteConfig] using hi
  · intro y
    refine ⟨permuteConfig π.symm y, ?_⟩
    funext i
    simp [permuteConfig]

lemma exists_canonical_perm {n m : ℕ} (hm : m ≤ n) (S : Finset (Fin n)) (hS : S.card = m) :
    ∃ π : Equiv.Perm (Fin n),
      ∀ (t : Fin n),
        π t =
          if ht : t ∈ S then
            leftIndex hm ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
          else
            rightIndex hm ((Sᶜ.orderIsoOfFin (by
              have hc := Finset.card_compl S
              simp only [Fintype.card_fin] at hc
              omega)).symm ⟨t, by simpa using ht⟩) := by
  have hSc : Sᶜ.card = n - m := by
    have hc := Finset.card_compl S
    simp only [Fintype.card_fin] at hc
    omega
  let toF : Fin n → Fin n := fun t =>
    if ht : t ∈ S then
      leftIndex hm ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
    else
      rightIndex hm ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩)
  let invF : Fin n → Fin n := fun j =>
    if hj : j.1 < m then
      (S.orderIsoOfFin hS ⟨j.1, hj⟩).1
    else
      (Sᶜ.orderIsoOfFin hSc ⟨j.1 - m, by omega⟩).1
  refine ⟨
    { toFun := toF
      invFun := invF
      left_inv := fun t => by
        dsimp only [toF, invF]
        by_cases ht : t ∈ S
        · simp only [ht, dite_true, leftIndex, Fin.is_lt, Fin.eta]
          have h := (S.orderIsoOfFin hS).apply_symm_apply ⟨t, ht⟩
          exact congrArg Subtype.val h
        · have hnot : ¬ (rightIndex hm ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩)).1 < m := by
            simp only [rightIndex]
            omega
          simp only [ht, dite_false, hnot]
          have hsub : (⟨(rightIndex hm ((Sᶜ.orderIsoOfFin hSc).symm
              ⟨t, by simpa using ht⟩)).1 - m, by omega⟩ : Fin (n - m)) =
              (Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩ := by
            apply Fin.ext
            change (m + ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩).1) - m = _
            omega
          have h := (Sᶜ.orderIsoOfFin hSc).apply_symm_apply ⟨t, by simpa using ht⟩
          rw [hsub]
          exact congrArg Subtype.val h
      right_inv := fun j => by
        dsimp only [toF, invF]
        by_cases hj : j.1 < m
        · have hmem : (S.orderIsoOfFin hS ⟨j.1, hj⟩).1 ∈ S := (S.orderIsoOfFin hS ⟨j.1, hj⟩).2
          simp only [hj, dite_true, hmem]
          have hsym : (S.orderIsoOfFin hS).symm ⟨(S.orderIsoOfFin hS ⟨j.1, hj⟩).1, hmem⟩ =
              ⟨j.1, hj⟩ := (S.orderIsoOfFin hS).symm_apply_apply ⟨j.1, hj⟩
          rw [hsym]
          exact Fin.ext rfl
        · have hmemc : (Sᶜ.orderIsoOfFin hSc ⟨j.1 - m, by omega⟩).1 ∈ Sᶜ :=
            (Sᶜ.orderIsoOfFin hSc ⟨j.1 - m, by omega⟩).2
          have hnot : (Sᶜ.orderIsoOfFin hSc ⟨j.1 - m, by omega⟩).1 ∉ S :=
            Finset.mem_compl.mp hmemc
          simp only [hj, dite_false, hnot]
          have hsym : (Sᶜ.orderIsoOfFin hSc).symm
              ⟨(Sᶜ.orderIsoOfFin hSc ⟨j.1 - m, by omega⟩).1, hmemc⟩ =
              ⟨j.1 - m, by omega⟩ := (Sᶜ.orderIsoOfFin hSc).symm_apply_apply ⟨j.1 - m, by omega⟩
          rw [hsym]
          apply Fin.ext
          change m + (j.1 - m) = j.1
          omega },
    fun t => rfl⟩

lemma hasMaximallyMixed_of_same_cut {n d m : ℕ} (hm : m ≤ n)
    (ψ : StateVector n d) (π₁ π₂ : Equiv.Perm (Fin n))
    (hsame : ∀ t : Fin n, (π₁ t).1 < m ↔ (π₂ t).1 < m)
    (h1 : HasMaximallyMixedFirstReduction (n := n) (d := d) m hm (permuteState π₁ ψ)) :
    HasMaximallyMixedFirstReduction (n := n) (d := d) m hm (permuteState π₂ ψ) := by
  let σL : Equiv.Perm (Fin m) :=
    { toFun := fun i => ⟨(π₂ (π₁.symm (leftIndex hm i))).1,
        (hsame (π₁.symm (leftIndex hm i))).mp (by simp [leftIndex, i.2])⟩
      invFun := fun i => ⟨(π₁ (π₂.symm (leftIndex hm i))).1,
        (hsame (π₂.symm (leftIndex hm i))).mpr (by simp [leftIndex, i.2])⟩
      left_inv := fun i => by
        apply Fin.ext
        dsimp only
        have h' : leftIndex hm ⟨(π₂ (π₁.symm (leftIndex hm i))).1,
            (hsame (π₁.symm (leftIndex hm i))).mp (by simp [leftIndex, i.2])⟩ =
            π₂ (π₁.symm (leftIndex hm i)) := Fin.ext rfl
        rw [h', π₂.symm_apply_apply, π₁.apply_symm_apply]
        rfl
      right_inv := fun i => by
        apply Fin.ext
        dsimp only
        have h' : leftIndex hm ⟨(π₁ (π₂.symm (leftIndex hm i))).1,
            (hsame (π₂.symm (leftIndex hm i))).mpr (by simp [leftIndex, i.2])⟩ =
            π₁ (π₂.symm (leftIndex hm i)) := Fin.ext rfl
        rw [h', π₁.symm_apply_apply, π₂.apply_symm_apply]
        rfl }
  have hge_to : ∀ j : Fin (n - m), m ≤ (π₂ (π₁.symm (rightIndex hm j))).1 := by
    intro j
    by_contra hlt
    push Not at hlt
    have hlt1 := (hsame (π₁.symm (rightIndex hm j))).mpr hlt
    simp only [π₁.apply_symm_apply, rightIndex] at hlt1
    omega
  have hge_inv : ∀ j : Fin (n - m), m ≤ (π₁ (π₂.symm (rightIndex hm j))).1 := by
    intro j
    by_contra hlt
    push Not at hlt
    have hlt2 := (hsame (π₂.symm (rightIndex hm j))).mp hlt
    simp only [π₂.apply_symm_apply, rightIndex] at hlt2
    omega
  let σR : Equiv.Perm (Fin (n - m)) :=
    { toFun := fun j => ⟨(π₂ (π₁.symm (rightIndex hm j))).1 - m,
        by
          have hlt := (π₂ (π₁.symm (rightIndex hm j))).2
          have hge := hge_to j
          omega⟩
      invFun := fun j => ⟨(π₁ (π₂.symm (rightIndex hm j))).1 - m,
        by
          have hlt := (π₁ (π₂.symm (rightIndex hm j))).2
          have hge := hge_inv j
          omega⟩
      left_inv := fun j => by
        apply Fin.ext
        dsimp only
        have hge := hge_to j
        have h' : rightIndex hm ⟨(π₂ (π₁.symm (rightIndex hm j))).1 - m,
            by have := (π₂ (π₁.symm (rightIndex hm j))).2; omega⟩ =
            π₂ (π₁.symm (rightIndex hm j)) := by
          apply Fin.ext
          change m + ((π₂ (π₁.symm (rightIndex hm j))).1 - m) = _
          omega
        rw [h', π₂.symm_apply_apply, π₁.apply_symm_apply]
        change (m + j.1) - m = j.1
        omega
      right_inv := fun j => by
        apply Fin.ext
        dsimp only
        have hge := hge_inv j
        have h' : rightIndex hm ⟨(π₁ (π₂.symm (rightIndex hm j))).1 - m,
            by have := (π₁ (π₂.symm (rightIndex hm j))).2; omega⟩ =
            π₁ (π₂.symm (rightIndex hm j)) := by
          apply Fin.ext
          change m + ((π₁ (π₂.symm (rightIndex hm j))).1 - m) = _
          omega
        rw [h', π₁.symm_apply_apply, π₂.apply_symm_apply]
        change (m + j.1) - m = j.1
        omega }
  have hcfg : ∀ (x : Config m d) (z : Config (n - m) d),
      permuteConfig π₂ (combineFirst (n := n) (d := d) m hm x z) =
      permuteConfig π₁ (combineFirst (n := n) (d := d) m hm (permuteConfig σL x) (permuteConfig σR z)) := by
    intro x z
    funext t
    simp only [permuteConfig, combineFirst]
    by_cases ht1 : (π₁ t).1 < m
    · have ht2 : (π₂ t).1 < m := (hsame t).mp ht1
      simp only [ht1, ht2, dite_true]
      congr 1
      apply Fin.ext
      have hl : leftIndex hm ⟨(π₁ t).1, ht1⟩ = π₁ t := Fin.ext rfl
      simp only [σL, Equiv.coe_fn_mk, hl, π₁.symm_apply_apply]
    · have ht2 : ¬ (π₂ t).1 < m := fun h => ht1 ((hsame t).mpr h)
      simp only [ht1, ht2, dite_false]
      congr 1
      apply Fin.ext
      have hr : rightIndex hm ⟨(π₁ t).1 - m, by omega⟩ = π₁ t := by
        apply Fin.ext
        simp only [rightIndex]
        omega
      simp only [σR, Equiv.coe_fn_mk, hr, π₁.symm_apply_apply]
  rw [HasMaximallyMixedFirstReduction] at h1 ⊢
  ext x y
  have hred_eq :
      reducedDensityFirst (n := n) (d := d) m hm (permuteState π₂ ψ) x y =
      reducedDensityFirst (n := n) (d := d) m hm (permuteState π₁ ψ)
        (permuteConfig σL x) (permuteConfig σL y) := by
    simp only [reducedDensityFirst, permuteState_apply, hcfg]
    exact Fintype.sum_bijective (permuteConfig σR) (permuteConfig_bijective σR) _ _ (fun _ => rfl)
  rw [hred_eq, h1, maximallyMixed_apply, maximallyMixed_apply]
  have hiff : permuteConfig σL x = permuteConfig σL y ↔ x = y :=
    (permuteConfig_bijective σL).1.eq_iff
  simp [hiff]


/-- The cut permutation `π_S` produced by `exists_canonical_perm` indeed rearranges the
configuration summands of the reduced density matrix into the canonical cut order. -/
lemma permuteConfig_combineFirst_cut (S : Finset (Fin (2 * k))) (hS : S.card = k)
    (hk : k ≤ 2 * k) (π : Equiv.Perm (Fin (2 * k)))
    (hπ : ∀ t : Fin (2 * k),
      π t =
        if ht : t ∈ S then
          leftIndex hk ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
        else
          rightIndex hk ((Sᶜ.orderIsoOfFin (card_compl_cut S hS)).symm ⟨t, by simpa using ht⟩))
    (x : Config k d) (z : Config (2 * k - k) d) :
    permuteConfig π (combineFirst (n := 2 * k) (d := d) k hk x z) =
      cutConfig S hS x z := by
  funext t
  simp only [permuteConfig, hπ t]
  by_cases ht : t ∈ S <;> simp [cutConfig, ht]

/-- The reduced density matrix of `permuteState π ψ` on the first `k` parties, written with
the canonical row reindexing induced by the cut `S`: its `(x, y)` entry is the sum over
`z` of `ψ (cutConfig S hS x z) * star (ψ (cutConfig S hS y z))`. -/
theorem reducedDensityFirst_permuteState_eq_sum_cutConfig
    (S : Finset (Fin (2 * k))) (hS : S.card = k) (hk : k ≤ 2 * k)
    (π : Equiv.Perm (Fin (2 * k)))
    (hπ : ∀ t : Fin (2 * k),
      π t =
        if ht : t ∈ S then
          leftIndex hk ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
        else
          rightIndex hk ((Sᶜ.orderIsoOfFin (card_compl_cut S hS)).symm ⟨t, by simpa using ht⟩))
    (ψ : StateVector (2 * k) d) (x y : Config k d) :
    reducedDensityFirst (n := 2 * k) (d := d) k hk (permuteState π ψ) x y =
      ∑ z : Config (2 * k - k) d,
        ψ (cutConfig S hS x z) * star (ψ (cutConfig S hS y z)) := by
  simp only [reducedDensityFirst, permuteState_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [permuteConfig_combineFirst_cut S hS hk π hπ x z,
    permuteConfig_combineFirst_cut S hS hk π hπ y z]

/-- The cut matrix: entry `(x, z)` is the amplitude of `ψ` on the canonical configuration
with left data `x` and right data `z`. Its Gram matrix `A_S * A_Sᴴ` is the reduced density
matrix of the canonically permuted state. -/
noncomputable def cutMatrix (S : Finset (Fin (2 * k))) (hS : S.card = k)
    (ψ : StateVector (2 * k) d) : Matrix (Config k d) (Config (2 * k - k) d) ℂ :=
  fun x z => ψ (cutConfig S hS x z)

/-- Matrix form of the reindexing identity: the first `k`-party reduction of
`permuteState π ψ` is the Gram matrix `A_S * A_Sᴴ` of the cut matrix `A_S`. -/
theorem reducedDensityFirst_permuteState_eq_cutMatrix_mul_conjTranspose
    (S : Finset (Fin (2 * k))) (hS : S.card = k) (hk : k ≤ 2 * k)
    (π : Equiv.Perm (Fin (2 * k)))
    (hπ : ∀ t : Fin (2 * k),
      π t =
        if ht : t ∈ S then
          leftIndex hk ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
        else
          rightIndex hk ((Sᶜ.orderIsoOfFin (card_compl_cut S hS)).symm ⟨t, by simpa using ht⟩))
    (ψ : StateVector (2 * k) d) :
    reducedDensityFirst (n := 2 * k) (d := d) k hk (permuteState π ψ) =
      cutMatrix S hS ψ * (cutMatrix S hS ψ).conjTranspose := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, cutMatrix]
  exact reducedDensityFirst_permuteState_eq_sum_cutConfig S hS hk π hπ ψ x y

/-- **B2, anchored cut.** If the Gram matrix of the cut matrix is the maximally mixed
matrix on `k` parties, then the canonically permuted state has maximally mixed first `k`
parties. -/
theorem hasMaximallyMixedFirstReduction_of_cutMatrix
    (S : Finset (Fin (2 * k))) (hS : S.card = k) (hk : k ≤ 2 * k)
    (π : Equiv.Perm (Fin (2 * k)))
    (hπ : ∀ t : Fin (2 * k),
      π t =
        if ht : t ∈ S then
          leftIndex hk ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
        else
          rightIndex hk ((Sᶜ.orderIsoOfFin (card_compl_cut S hS)).symm ⟨t, by simpa using ht⟩))
    (ψ : StateVector (2 * k) d)
    (hA : cutMatrix S hS ψ * (cutMatrix S hS ψ).conjTranspose = maximallyMixed k d) :
    HasMaximallyMixedFirstReduction (n := 2 * k) (d := d) k hk (permuteState π ψ) := by
  rw [HasMaximallyMixedFirstReduction,
    reducedDensityFirst_permuteState_eq_cutMatrix_mul_conjTranspose S hS hk π hπ ψ, hA]

/-- Existence form of B2: for every cut `S` there is a permutation `πS` (the one produced by
`exists_canonical_perm`) realising the canonical cut reindexing, and the anchored cut
hypothesis then gives the maximally mixed first `k` parties for `permuteState πS ψ`. -/
theorem exists_perm_cut_reduction
    (S : Finset (Fin (2 * k))) (hS : S.card = k) (hk : k ≤ 2 * k)
    (ψ : StateVector (2 * k) d) :
    ∃ πS : Equiv.Perm (Fin (2 * k)),
      (∀ x y : Config k d,
        reducedDensityFirst (n := 2 * k) (d := d) k hk (permuteState πS ψ) x y =
          ∑ z : Config (2 * k - k) d,
            ψ (cutConfig S hS x z) * star (ψ (cutConfig S hS y z))) ∧
      (cutMatrix S hS ψ * (cutMatrix S hS ψ).conjTranspose = maximallyMixed k d →
        HasMaximallyMixedFirstReduction (n := 2 * k) (d := d) k hk
          (permuteState πS ψ)) := by
  obtain ⟨πS, hπS⟩ := exists_canonical_perm (n := 2 * k) (m := k) hk S hS
  exact ⟨πS,
    reducedDensityFirst_permuteState_eq_sum_cutConfig S hS hk πS hπS ψ,
    hasMaximallyMixedFirstReduction_of_cutMatrix S hS hk πS hπS ψ⟩

/-- **B3, cut transport.** The canonical permutation attached to `S` has left-half cut
exactly `S`. -/
lemma canonical_perm_cut (S : Finset (Fin (2 * k))) (hS : S.card = k) (hk : k ≤ 2 * k)
    (π : Equiv.Perm (Fin (2 * k)))
    (hπ : ∀ t : Fin (2 * k),
      π t =
        if ht : t ∈ S then
          leftIndex hk ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
        else
          rightIndex hk ((Sᶜ.orderIsoOfFin (card_compl_cut S hS)).symm ⟨t, by simpa using ht⟩)) :
    ∀ t : Fin (2 * k), (π t).1 < k ↔ t ∈ S := by
  intro t
  rw [hπ t]
  by_cases ht : t ∈ S
  · rw [dif_pos ht]
    exact ⟨fun _ => ht, fun _ => by simp [leftIndex]⟩
  · rw [dif_neg ht]
    exact ⟨fun h => absurd h (by simp only [rightIndex]; omega), fun h => absurd h ht⟩

/-- **B3.** Any permutation `π` whose left half is exactly the cut `S` gives the same
maximally mixed reduction as the canonical one, hence the anchored cut hypothesis
`A_S * A_Sᴴ = maximallyMixed k d` suffices for `permuteState π ψ` as well. -/
theorem hasMaximallyMixedFirstReduction_of_cut_eq
    (S : Finset (Fin (2 * k))) (hS : S.card = k) (hk : k ≤ 2 * k)
    (ψ : StateVector (2 * k) d) (π : Equiv.Perm (Fin (2 * k)))
    (hcut : ∀ t : Fin (2 * k), (π t).1 < k ↔ t ∈ S)
    (hA : cutMatrix S hS ψ * (cutMatrix S hS ψ).conjTranspose = maximallyMixed k d) :
    HasMaximallyMixedFirstReduction (n := 2 * k) (d := d) k hk (permuteState π ψ) := by
  obtain ⟨πS, hπS⟩ := exists_canonical_perm (n := 2 * k) (m := k) hk S hS
  have hcanon : ∀ t : Fin (2 * k), (πS t).1 < k ↔ t ∈ S :=
    canonical_perm_cut S hS hk πS hπS
  have hsame : ∀ t : Fin (2 * k), (πS t).1 < k ↔ (π t).1 < k :=
    fun t => (hcanon t).trans (hcut t).symm
  exact hasMaximallyMixed_of_same_cut hk ψ πS π hsame
    (hasMaximallyMixedFirstReduction_of_cutMatrix S hS hk πS hπS ψ hA)

/-- Sanity check: the concrete instance `k = 5`, `d = 3` (the `ame_10_6` shape) satisfies
the same statements, and the cut hypothesis imports directly from the matrix identity. -/
example (S : Finset (Fin 10)) (hS : S.card = 5) (ψ : StateVector 10 3)
    (hA : cutMatrix (k := 5) (d := 3) S hS ψ *
      (cutMatrix (k := 5) (d := 3) S hS ψ).conjTranspose = maximallyMixed 5 3) :
    ∀ (π : Equiv.Perm (Fin 10)), (∀ t : Fin 10, (π t).1 < 5 ↔ t ∈ S) →
      HasMaximallyMixedFirstReduction (n := 10) (d := 3) 5 (by omega)
        (permuteState π ψ) := by
  intro π hπ
  exact hasMaximallyMixedFirstReduction_of_cut_eq (k := 5) (d := 3) S hS (by omega) ψ π hπ hA

end OMA.H2Cuts

namespace OMA.H2Proof

open scoped BigOperators
open OpenQuantumProblem35
open OMA.H2Core
open OMA.H2Cuts

private lemma h2Sc {k : ℕ} (S : Finset (Fin (2 * k))) (hS : S.card = k) : Sᶜ.card = k := by
  have hc := Finset.card_compl S
  simp only [Fintype.card_fin] at hc
  omega

private noncomputable def h2Matrix {k d : ℕ} (ψ : StateVector (2 * k) d)
    (S : Finset (Fin (2 * k))) (hS : S.card = k) :
    Matrix (Config k d) (Config k d) ℂ :=
  H2Core.cutMatrix ψ S hS (h2Sc S hS)

private lemma h2Matrix_eq_of_eq {k d : ℕ} (ψ : StateVector (2 * k) d)
    {S T : Finset (Fin (2 * k))} (e : S = T) (hS : S.card = k) (hT : T.card = k) :
    h2Matrix ψ S hS = h2Matrix ψ T hT := by
  cases e
  rfl

private lemma star_maximallyMixed {m d : ℕ} (x y : Config m d) :
    star (maximallyMixed m d x y) = maximallyMixed m d x y := by
  rw [maximallyMixed_apply]
  split_ifs <;> simp [Complex.star_def]

/-- The square H2 cut matrix and the rectangular cut matrix of `H2Cuts` have the same Gram
identity after rewriting `2 * k - k = k`. -/
private lemma h2_gram_iff {k d : ℕ} (ψ : StateVector (2 * k) d)
    (S : Finset (Fin (2 * k))) (hS : S.card = k) :
    H2Cuts.cutMatrix S hS ψ * (H2Cuts.cutMatrix S hS ψ).conjTranspose = maximallyMixed k d ↔
      h2Matrix ψ S hS * (h2Matrix ψ S hS).conjTranspose = maximallyMixed k d := by
  classical
  have h2k : 2 * k - k = k := by omega
  let e : Fin (2 * k - k) ≃ Fin k := finCongr h2k
  let E : Config (2 * k - k) d ≃ Config k d := Equiv.piCongrLeft (fun _ => Fin d) e
  have hconfig (x : Config k d) (z : Config (2 * k - k) d) :
      H2Cuts.cutConfig S hS x z = H2Core.cutConfig S hS (h2Sc S hS) (x, E z) := by
    funext t
    by_cases ht : t ∈ S
    · simp [H2Cuts.cutConfig, H2Core.cutConfig, ht]
    · simp only [H2Cuts.cutConfig, H2Core.cutConfig, dif_neg ht]
      change z ((Sᶜ.orderIsoOfFin (H2Cuts.card_compl_cut S hS)).symm ⟨t, _⟩) =
        z (e.symm ((Sᶜ.orderIsoOfFin (h2Sc S hS)).symm ⟨t, _⟩))
      congr 1
  have hentry (x : Config k d) (z : Config (2 * k - k) d) :
      H2Cuts.cutMatrix S hS ψ x z = h2Matrix ψ S hS x (E z) :=
    congrArg ψ (hconfig x z)
  have hsum (x y : Config k d) :
      (∑ z : Config (2 * k - k) d,
        H2Cuts.cutMatrix S hS ψ x z * star (H2Cuts.cutMatrix S hS ψ y z)) =
      ∑ z : Config k d, h2Matrix ψ S hS x z * star (h2Matrix ψ S hS y z) := by
    rw [← Equiv.sum_comp E
      (fun z => h2Matrix ψ S hS x z * star (h2Matrix ψ S hS y z))]
    exact Finset.sum_congr rfl fun z _ => by rw [← hentry x z, ← hentry y z]
  constructor <;> intro h <;> ext x y <;>
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, hsum] using
      congrFun (congrFun h x) y

private noncomputable def compIndex {k : ℕ} (S : Finset (Fin (2 * k))) (hS : S.card = k)
    (hScc : (Sᶜ)ᶜ.card = k) : Fin k ≃ Fin k :=
  (S.orderIsoOfFin hS).toEquiv.trans
    ((Equiv.subtypeEquivRight
      (p := fun t => t ∈ S) (q := fun t => t ∈ (Sᶜ)ᶜ) (fun t => by simp)).trans
      (Sᶜᶜ.orderIsoOfFin hScc).symm.toEquiv)

private lemma compIndex_apply {k : ℕ} (S : Finset (Fin (2 * k))) (hS : S.card = k)
    (hScc : (Sᶜ)ᶜ.card = k) (t : Fin (2 * k)) (ht : t ∈ S) :
    compIndex S hS hScc ((S.orderIsoOfFin hS).symm ⟨t, ht⟩) =
      (Sᶜᶜ.orderIsoOfFin hScc).symm ⟨t, by simp [ht]⟩ := by
  simp [compIndex]
  rfl

private lemma cutMatrix_compl_apply {k d : ℕ} (ψ : StateVector (2 * k) d)
    (S : Finset (Fin (2 * k))) (hS : S.card = k) (hSc : Sᶜ.card = k)
    (hScc : (Sᶜ)ᶜ.card = k) (x z : Config k d) :
    H2Core.cutMatrix ψ Sᶜ hSc hScc x z =
      H2Core.cutMatrix ψ S hS hSc
        ((Equiv.piCongrLeft (fun _ => Fin d) (compIndex S hS hScc)).symm z) x := by
  change ψ (H2Core.cutConfig Sᶜ hSc hScc (x, z)) =
    ψ (H2Core.cutConfig S hS hSc
      ((Equiv.piCongrLeft (fun _ => Fin d) (compIndex S hS hScc)).symm z, x))
  apply congrArg (fun y => ψ y)
  funext t
  by_cases ht : t ∈ S
  · have ht' : t ∉ Sᶜ := by simpa using ht
    simp only [H2Core.cutConfig]
    rw [dif_neg ht', dif_pos ht]
    rw [Equiv.piCongrLeft_symm_apply]
    rw [compIndex_apply S hS hScc t ht]
  · have ht' : t ∈ Sᶜ := by simpa using ht
    simp only [H2Core.cutConfig]
    rw [dif_pos ht', dif_neg ht]

/-- Complementing an anchored cut turns the Gram identity into the same identity on the
complementary cut; this is where the one-sided inverse theorem for square matrices is used. -/
private lemma h2Matrix_compl_gram {k d : ℕ} (hd : 1 ≤ d) (ψ : StateVector (2 * k) d)
    (S : Finset (Fin (2 * k))) (hS : S.card = k)
    (h : h2Matrix ψ S hS * (h2Matrix ψ S hS).conjTranspose = maximallyMixed k d) :
    h2Matrix ψ Sᶜ (h2Sc S hS) * (h2Matrix ψ Sᶜ (h2Sc S hS)).conjTranspose =
      maximallyMixed k d := by
  let hSc : Sᶜ.card = k := h2Sc S hS
  let hScc : (Sᶜ)ᶜ.card = k := h2Sc Sᶜ hSc
  let A : Matrix (Config k d) (Config k d) ℂ := H2Core.cutMatrix ψ S hS hSc
  let B : Matrix (Config k d) (Config k d) ℂ := H2Core.cutMatrix ψ Sᶜ hSc hScc
  let e : Fin k ≃ Fin k := compIndex S hS hScc
  let σ : Config k d ≃ Config k d := (Equiv.piCongrLeft (fun _ => Fin d) e).symm
  have hA : A * A.conjTranspose = maximallyMixed k d := h
  have hA2 : A.conjTranspose * A = maximallyMixed k d :=
    H2Core.conjTranspose_mul_eq_maximallyMixed hd A hA
  have hentry (x z : Config k d) : B x z = A (σ z) x := by
    exact cutMatrix_compl_apply ψ S hS hSc hScc x z
  have hstar (x y : Config k d) :
      (B * B.conjTranspose) x y = star ((A.conjTranspose * A) x y) := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    calc
      (∑ z, B x z * star (B y z)) =
          ∑ z, A (σ z) x * star (A (σ z) y) := by
            apply Finset.sum_congr rfl
            intro z _
            rw [hentry x z, hentry y z]
      _ = ∑ w, A w x * star (A w y) :=
            Equiv.sum_comp σ (fun w => A w x * star (A w y))
      _ = star (∑ w, star (A w x) * A w y) := by
            simp only [star_sum, star_mul, star_star, mul_comm]
      _ = star ((A.conjTranspose * A) x y) := by
            rw [Matrix.mul_apply]
            simp only [Matrix.conjTranspose_apply]
  change B * B.conjTranspose = maximallyMixed k d
  ext x y
  rw [hstar x y, hA2, star_maximallyMixed]

end OMA.H2Proof

open OpenQuantumProblem35
open OMA.H2Core
open OMA.H2Cuts
open OMA.H2Proof

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_10_6_open_R1.H2 := by
  intro k d hk hd ψ hψ
  have hk2 : k ≤ 2 * k := by omega
  let S0 : Finset (Fin (2 * k)) := Finset.univ.filter (fun t => t.1 < k)
  have hS0 : S0.card = k := by
    have hbij : S0.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun t ht => ⟨t.1, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro t₁ _ t₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i _
        refine ⟨leftIndex hk2 i, ?_, ?_⟩
        · simp [S0, leftIndex, i.2]
        · exact Fin.ext (by simp [leftIndex])
    simpa using hbij
  have h0S0 : (⟨0, by omega⟩ : Fin (2 * k)) ∈ S0 := by
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hnorm : IsNormalized ψ := by
    have hSc0 : S0ᶜ.card = k := by
      have hc := Finset.card_compl S0
      simp only [Fintype.card_fin] at hc
      omega
    have hcut := hψ S0 hS0 h0S0
    dsimp only at hcut
    apply H2Core.isNormalized_of_cut (k := k) (d := d) (by omega) ψ S0 hS0 hSc0
    unfold H2Core.cutMatrix H2Core.cutConfig
    exact hcut
  refine ⟨hnorm, ?_⟩
  intro π
  let T : Finset (Fin (2 * k)) := Finset.univ.filter (fun t => (π t).1 < k)
  have hT : T.card = k := by
    have hbij : T.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun t ht => ⟨(π t).1, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro t₁ _ t₂ _ h
        exact π.injective (Fin.ext (by simpa using congrArg Fin.val h))
      · intro i _
        refine ⟨π.symm (leftIndex hk2 i), ?_, ?_⟩
        · simp [T, leftIndex, i.2]
        · exact Fin.ext (by simp [leftIndex])
    simpa using hbij
  have hTcut : ∀ t : Fin (2 * k), (π t).1 < k ↔ t ∈ T := by
    intro t
    simp [T]
  have hA_T_h2 : h2Matrix ψ T hT * (h2Matrix ψ T hT).conjTranspose = maximallyMixed k d := by
    by_cases h0T : (⟨0, by omega⟩ : Fin (2 * k)) ∈ T
    · have h := hψ T hT h0T
      unfold h2Matrix H2Core.cutMatrix H2Core.cutConfig
      dsimp only at h
      exact h
    · let S : Finset (Fin (2 * k)) := Tᶜ
      have hS : S.card = k := by
        have hc := Finset.card_compl T
        simp only [Fintype.card_fin] at hc
        dsimp [S]
        omega
      have h0S : (⟨0, by omega⟩ : Fin (2 * k)) ∈ S := by
        simp [S, h0T]
      have hA_S : h2Matrix ψ S hS * (h2Matrix ψ S hS).conjTranspose = maximallyMixed k d := by
        have h := hψ S hS h0S
        unfold h2Matrix H2Core.cutMatrix H2Core.cutConfig
        dsimp only at h
        exact h
      have hcomp := h2Matrix_compl_gram (k := k) (d := d) (by omega) ψ S hS hA_S
      have hmat : h2Matrix ψ Sᶜ (h2Sc S hS) = h2Matrix ψ T hT :=
        h2Matrix_eq_of_eq ψ (by dsimp only [S]; exact compl_compl T) _ _
      rw [hmat] at hcomp
      exact hcomp
  have hA_T : H2Cuts.cutMatrix T hT ψ * (H2Cuts.cutMatrix T hT ψ).conjTranspose =
      maximallyMixed k d :=
    (h2_gram_iff ψ T hT).mpr hA_T_h2
  have hmm := H2Cuts.hasMaximallyMixedFirstReduction_of_cut_eq T hT hk2 ψ π hTcut hA_T
  have hdiv : 2 * k / 2 = k := by omega
  simpa [hdiv] using hmm
