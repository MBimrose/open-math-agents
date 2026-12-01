import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R6.H2.R1.H2.R3.H2: the four-point lines carrying an anchor of `B`
-- are at most `|B| * |T|` in number, which is subquadratic.
--
-- For every `L` in the family pick an anchor `a ∈ B ∩ L` and a second point `q ∈ U ∩ L`, `q ≠ a`
-- (a counted line meets `U` in exactly four points, so `U ∩ L` minus one point is nonempty).  The
-- assignment `L ↦ (a, q)` is injective: two distinct counted lines that produce the same ordered pair
-- would contain both `a` and `q`, two distinct points, hence coincide.  Therefore `|A| ≤ |B| * |U|`.
-- With `U ⊆ T` and `|B|² ≤ C |T|` this gives `4 s |A| ≤ 4 s |B| |T| ≤ |T|²` as soon as
-- `16 s² C ≤ |T|`.

namespace OMAStepE101Incident

open EuclideanGeometry Finset
open scoped Classical

/-! ## The geometric input: two distinct points determine a line -/

/-- A line counted by `linesWithPointsFor k S` is spanned by two distinct points of `S`. -/
theorem exists_affineSpan_pair_of_mem {k : ℕ} {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k S) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ ({p, q} : Set ℝ²) = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩ := hL
  exact ⟨p, hp, q, hq, hpq, rfl⟩

/-- **Two distinct points determine the line.** If `p ≠ q` both lie in the line spanned by
`p' ≠ q'`, then `p, q` span that same line. -/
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

/-! ## One ordered pair per line, injectively -/

/-- A counted four-point line of `U` that carries a point of `B` contributes a pair
`(a, q) ∈ B × U` with `a ∈ L`, `q ∈ L`, `a ≠ q`. -/
theorem exists_pair {U B : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hcount : ((L : Set ℝ²) ∩ (U : Set ℝ²)).ncard = 4) (hBL : ∃ a ∈ B, a ∈ (L : Set ℝ²)) :
    ∃ p : ℝ² × ℝ², p.1 ∈ B ∧ p.2 ∈ U ∧ p.1 ∈ (L : Set ℝ²) ∧ p.2 ∈ (L : Set ℝ²) ∧
      p.1 ≠ p.2 := by
  classical
  obtain ⟨a, haB, haL⟩ := hBL
  -- the points of `U` lying on `L`
  set F : Finset ℝ² := U.filter (fun q => q ∈ (L : Set ℝ²)) with hF
  have hFcoe : ((F : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (U : Set ℝ²) := by
    ext x
    simp only [hF, Finset.coe_filter, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe,
      and_comm]
  have hFcard : F.card = 4 := by
    rw [← Set.ncard_coe_finset, hFcoe, hcount]
  have hpos : 0 < (F.erase a).card := by
    by_cases haF : a ∈ F
    · have h := Finset.card_erase_add_one haF
      omega
    · rw [Finset.erase_eq_self.mpr haF, hFcard]
      norm_num
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
  obtain ⟨hqa, hqF⟩ := Finset.mem_erase.mp hq
  obtain ⟨hqU, hqL⟩ := Finset.mem_filter.mp hqF
  exact ⟨(a, q), haB, hqU, haL, hqL, fun h => hqa h.symm⟩

/-- **The counting bound.** A finite family of four-point lines of `U`, each carrying a point of `B`,
has cardinality at most `|B| * |U|`. -/
theorem card_le_mul (B U : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∃ a ∈ B, a ∈ (L : Set ℝ²)) :
    A.card ≤ B.card * U.card := by
  classical
  have hex : ∀ L ∈ A, ∃ p : ℝ² × ℝ², p.1 ∈ B ∧ p.2 ∈ U ∧ p.1 ∈ (L : Set ℝ²) ∧
      p.2 ∈ (L : Set ℝ²) ∧ p.1 ≠ p.2 := by
    intro L hL
    obtain ⟨hcount, hBL⟩ := hA L hL
    exact exists_pair hcount.2 hBL
  -- the ordered pair attached to each member of `A`
  set g : {L // L ∈ A} → ℝ² × ℝ² := fun x => Classical.choose (hex x.1 x.2) with hg
  have hspec : ∀ x : {L // L ∈ A},
      (g x).1 ∈ B ∧ (g x).2 ∈ U ∧ (g x).1 ∈ (x.1 : Set ℝ²) ∧ (g x).2 ∈ (x.1 : Set ℝ²) ∧
        (g x).1 ≠ (g x).2 := fun x => Classical.choose_spec (hex x.1 x.2)
  have hmap : Set.MapsTo g ↑A.attach ↑(B ×ˢ U) := by
    intro x _
    exact Finset.mem_product.mpr ⟨(hspec x).1, (hspec x).2.1⟩
  have hinj : (↑A.attach : Set {L // L ∈ A}).InjOn g := by
    intro x _ y _ hxy
    have h1 : (g x).1 = (g y).1 := congrArg Prod.fst hxy
    have h2 : (g x).2 = (g y).2 := congrArg Prod.snd hxy
    have hx := hspec x
    have hy := hspec y
    have hne : (g x).1 ≠ (g x).2 := hx.2.2.2.2
    have hLx : x.1 ∈ linesWithPointsFor 4 (U : Set ℝ²) := (hA x.1 x.2).1
    have hLy : y.1 ∈ linesWithPointsFor 4 (U : Set ℝ²) := (hA y.1 y.2).1
    have hEq : x.1 = y.1 :=
      eq_of_mem_of_mem hLx hLy hne hx.2.2.1 hx.2.2.2.1 (h1 ▸ hy.2.2.1) (h2 ▸ hy.2.2.2.1)
    exact Subtype.ext hEq
  have := Finset.card_le_card_of_injOn g hmap hinj
  rwa [Finset.card_attach, Finset.card_product] at this

/-! ## The step -/

theorem incident_bound : ∀ s C : ℕ, ∃ N : ℕ, ∀ T B U : Finset ℝ², N ≤ T.card →
    B.card ^ 2 ≤ C * T.card → U ⊆ T →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∃ a ∈ B, a ∈ L) →
      4 * s * A.card ≤ T.card ^ 2 := by
  intro s C
  -- `16 s² C ≤ |T|` is exactly what makes `4 s |B| ≤ |T|` (after squaring `|B|² ≤ C |T|`)
  refine ⟨max 1 (16 * s ^ 2 * C), ?_⟩
  intro T B U hN hcap hUT A hA
  have hnC : 16 * s ^ 2 * C ≤ T.card := le_trans (le_max_right _ _) hN
  -- squaring the cap on `B`
  have hsq : (4 * s * B.card) ^ 2 ≤ T.card ^ 2 := by
    have h1 : 16 * s ^ 2 * B.card ^ 2 ≤ 16 * s ^ 2 * (C * T.card) :=
      Nat.mul_le_mul_left _ hcap
    have h2 : (4 * s * B.card) ^ 2 = 16 * s ^ 2 * B.card ^ 2 := by ring
    have h3 : 16 * s ^ 2 * (C * T.card) = (16 * s ^ 2 * C) * T.card := by ring
    have h4 : (16 * s ^ 2 * C) * T.card ≤ T.card * T.card := Nat.mul_le_mul_right _ hnC
    have h5 : T.card * T.card = T.card ^ 2 := by ring
    calc (4 * s * B.card) ^ 2 = 16 * s ^ 2 * B.card ^ 2 := h2
      _ ≤ 16 * s ^ 2 * (C * T.card) := h1
      _ = (16 * s ^ 2 * C) * T.card := h3
      _ ≤ T.card * T.card := h4
      _ = T.card ^ 2 := h5
  have hBle : 4 * s * B.card ≤ T.card := by
    by_contra h
    push_neg at h
    exact absurd hsq (not_le.mpr (Nat.pow_lt_pow_left h (by norm_num)))
  have hAcard : A.card ≤ B.card * U.card := card_le_mul B U A hA
  have hUle : U.card ≤ T.card := Finset.card_le_card hUT
  calc 4 * s * A.card ≤ 4 * s * (B.card * U.card) := Nat.mul_le_mul_left _ hAcard
    _ = (4 * s * B.card) * U.card := by ring
    _ ≤ (4 * s * B.card) * T.card := Nat.mul_le_mul_left _ hUle
    _ ≤ T.card * T.card := Nat.mul_le_mul_right _ hBle
    _ = T.card ^ 2 := by ring

end OMAStepE101Incident

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3.H2 :=
  OMAStepE101Incident.incident_bound
