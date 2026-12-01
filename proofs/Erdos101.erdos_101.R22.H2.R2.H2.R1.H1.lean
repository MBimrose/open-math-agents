import OMAReductions.R_Erdos101_erdos_101_R22_H2_R2_H2_R1

/-!
# Erdős 101 — the five-point determinant formulation of `NonCollinearFor 5`

Step `H1` of the reduction `Erdos101.erdos_101.R22.H2.R2.H2.R1`: a finite point set has no five
collinear points if and only if no 5-subset of it has every triple with vanishing orientation
determinant.

Credit: @MBimrose
-/

open EuclideanGeometry
open scoped Classical

namespace G7Lead101

/-- If three points are collinear then the orientation determinant of the triple vanishes. -/
theorem det_eq_zero_of_collinear {a b c : ℝ²} (h : Collinear ℝ ({a, b, c} : Set ℝ²)) :
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
  have hmem : a ∈ ({a, b, c} : Set ℝ²) := by simp
  rw [collinear_iff_of_mem hmem] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨s, hs⟩ := hv c (by simp)
  have hb0 : b 0 - a 0 = r * v 0 := by rw [hr]; simp
  have hb1 : b 1 - a 1 = r * v 1 := by rw [hr]; simp
  have hc0 : c 0 - a 0 = s * v 0 := by rw [hs]; simp
  have hc1 : c 1 - a 1 = s * v 1 := by rw [hs]; simp
  rw [hb0, hb1, hc0, hc1]; ring

/-- Five points, every triple of which has vanishing orientation determinant, are collinear. -/
theorem collinear_of_five_det_zero {G : Finset ℝ²} (hG : G.card = 5)
    (hdet : ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0) :
    Collinear ℝ (G : Set ℝ²) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by rw [hG]; norm_num)
  have hu : b -ᵥ a ≠ 0 := fun h0 => hab (vsub_eq_zero_iff_eq.mp h0).symm
  refine (collinear_iff_of_mem (s := (G : Set ℝ²)) (p₀ := a) (by simpa using ha)).mpr
    ⟨b -ᵥ a, ?_⟩
  intro p hp
  have hd := hdet a ha b hb p hp
  rcases eq_or_ne (b 0 - a 0) 0 with h0 | h0
  · have hv1 : b 1 - a 1 ≠ 0 := by
      intro h1
      apply hu
      ext i
      fin_cases i <;> simp [h0, h1]
    have hp0 : p 0 - a 0 = 0 := by
      rw [h0] at hd
      have hz : (b 1 - a 1) * (p 0 - a 0) = 0 := by linarith
      exact (mul_eq_zero.mp hz).resolve_left hv1
    refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
    ext i
    fin_cases i
    · simp [h0]
      linarith
    · simp
      field_simp
      linarith
  · refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i
    fin_cases i
    · simp
      rw [div_mul_cancel₀ _ h0]
      ring
    · simp
      field_simp
      linarith


end G7Lead101

open G7Lead101 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22_H2_R2_H2_R1.H1 := by
  intro S
  constructor
  · -- a non-collinear-for-five set has no degenerate five-point subset
    intro hnc G hG hG5 hdet
    refine hnc (G : Set ℝ²) (fun x hx => hG hx) G.finite_toSet ?_ (collinear_of_five_det_zero hG5 hdet)
    simpa using hG5
  · -- every collinear five-set is caught by the determinant condition
    intro hback A hA hAfin hAn hcoll
    refine hback hAfin.toFinset ?_ ?_ ?_
    · intro x hx
      exact hA ((hAfin.mem_toFinset).mp hx)
    · rw [← Set.ncard_eq_toFinset_card A hAfin]; exact hAn
    · intro a ha b hb c hc
      refine det_eq_zero_of_collinear (Collinear.subset ?_ hcoll)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact (hAfin.mem_toFinset).mp ha
      · exact (hAfin.mem_toFinset).mp hb
      · exact (hAfin.mem_toFinset).mp hc
