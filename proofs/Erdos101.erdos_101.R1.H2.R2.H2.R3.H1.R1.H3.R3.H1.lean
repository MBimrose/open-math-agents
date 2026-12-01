import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R1_H3_R3
import Mathlib

/-!
  Step `Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R1.H3.R3.H1`:
  the degree bound `3 * d_p + 1 ≤ n` for 4-point lines through a fixed point `p`.

  Every counted line `L` through `p` contains exactly 4 points of `S`, one of them `p`, so
  the remaining three lie in `S \ {p}`.  Two distinct counted lines through `p` cannot share
  two points (two distinct points determine a line), so these 3-element sets are pairwise
  disjoint inside `S \ {p}`.  Adding up: `3 * d_p ≤ n - 1`, i.e. `3 * d_p + 1 ≤ n`.
  (`NonCollinearFor 5` is not used; the count is purely combinatorial.)
-/

namespace OMAProof101Degree

open EuclideanGeometry Finset
open scoped Classical

/-- A line counted by `linesWithPointsFor k S` is spanned by two distinct points of `S`. -/
theorem exists_affineSpan_pair_of_mem {k : ℕ} {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k S) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ ({p, q} : Set ℝ²) = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩ := hL
  exact ⟨p, hp, q, hq, hpq, rfl⟩

/-- **Two distinct points determine the line.** -/
theorem affineSpan_pair_eq_of_mem {p q p' q' : ℝ²} (hpq : p ≠ q) (hp'q' : p' ≠ q')
    (hp : p ∈ affineSpan ℝ ({p', q'} : Set ℝ²)) (hq : q ∈ affineSpan ℝ ({p', q'} : Set ℝ²)) :
    affineSpan ℝ ({p, q} : Set ℝ²) = affineSpan ℝ ({p', q'} : Set ℝ²) := by
  have hcol : Collinear ℝ ({p, q, p', q'} : Set ℝ²) :=
    collinear_insert_insert_of_mem_affineSpan_pair hp hq
  rw [Collinear.affineSpan_eq_of_ne hcol (by simp) (by simp) hpq,
    Collinear.affineSpan_eq_of_ne hcol (by simp) (by simp) hp'q']

/-- **Two counted lines sharing two distinct points coincide.** -/
theorem eq_of_mem_of_mem {k : ℕ} {S : Set ℝ²} {L L' : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k S) (hL' : L' ∈ linesWithPointsFor k S) {p q : ℝ²}
    (hpq : p ≠ q) (hpL : p ∈ L) (hqL : q ∈ L) (hpL' : p ∈ L') (hqL' : q ∈ L') : L = L' := by
  obtain ⟨p₁, -, q₁, -, hp₁q₁, rfl⟩ := exists_affineSpan_pair_of_mem hL
  obtain ⟨p₂, -, q₂, -, hp₂q₂, rfl⟩ := exists_affineSpan_pair_of_mem hL'
  have e₁ : affineSpan ℝ ({p, q} : Set ℝ²) = affineSpan ℝ ({p₁, q₁} : Set ℝ²) :=
    affineSpan_pair_eq_of_mem hpq hp₁q₁ hpL hqL
  have e₂ : affineSpan ℝ ({p, q} : Set ℝ²) = affineSpan ℝ ({p₂, q₂} : Set ℝ²) :=
    affineSpan_pair_eq_of_mem hpq hp₂q₂ hpL' hqL'
  rw [← e₁, e₂]

/-- A counted 4-point line meets `S` in exactly 4 points. -/
theorem l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun q => q ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun q => q ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

theorem main : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R1_H3_R3.H1 := by
  intro S _ A hA p hp
  classical
  set Ap : Finset (AffineSubspace ℝ ℝ²) := A.filter (fun L => p ∈ L) with hAp
  set f : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase p with hf
  -- each counted line through `p` leaves exactly three points of `S \ {p}`
  have hf3 : ∀ L ∈ Ap, (f L).card = 3 := by
    intro L hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
    have hpL : p ∈ L := (Finset.mem_filter.mp hL).2
    have h4 : (S.filter (fun q => q ∈ L)).card = 4 := l4_four (hA L hLA)
    have hpS : p ∈ S.filter (fun q => q ∈ L) := by
      simp only [Finset.mem_filter]
      exact ⟨hp, hpL⟩
    show ((S.filter (fun q => q ∈ L)).erase p).card = 3
    rw [Finset.card_erase_of_mem hpS, h4]
  -- distinct lines through `p` give disjoint 3-element sets
  have hdisj : ∀ L ∈ Ap, ∀ L' ∈ Ap, L ≠ L' → Disjoint (f L) (f L') := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro q hq hq'
    have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
    have hL'A : L' ∈ A := (Finset.mem_filter.mp hL').1
    have hpL : p ∈ L := (Finset.mem_filter.mp hL).2
    have hpL' : p ∈ L' := (Finset.mem_filter.mp hL').2
    have hqL : q ∈ L := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2
    have hqL' : q ∈ L' := (Finset.mem_filter.mp (Finset.mem_erase.mp hq').2).2
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    exact hne (eq_of_mem_of_mem (hA L hLA) (hA L' hL'A) hqp.symm hpL hqL hpL' hqL')
  have hcardU : (Ap.biUnion f).card = 3 * Ap.card := by
    rw [Finset.card_biUnion hdisj]
    rw [Finset.sum_congr rfl (fun L hL => hf3 L hL)]
    simp [Finset.sum_const, mul_comm]
  have hsub : Ap.biUnion f ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, hL, hqf⟩ := Finset.mem_biUnion.mp hq
    have hqS : q ∈ S := (Finset.mem_filter.mp (Finset.mem_erase.mp hqf).2).1
    have hqp : q ≠ p := (Finset.mem_erase.mp hqf).1
    exact Finset.mem_erase.mpr ⟨hqp, hqS⟩
  have hE : (S.erase p).card = S.card - 1 := Finset.card_erase_of_mem hp
  have hle : 3 * Ap.card ≤ S.card - 1 := by
    rw [← hcardU, ← hE]
    exact Finset.card_le_card hsub
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hp⟩
  omega

end OMAProof101Degree

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R1_H3_R3.H1 :=
  OMAProof101Degree.main
