import OMAReductions.R_Erdos101_erdos_101_R16_H2_R3_H2_R1

/-!
# Step `Erdos101.erdos_101.R16.H2.R3.H2.R1.H1`

`NonCollinearFor 5 (S : Set ℝ²)` says that no 5-element subset of `S` is collinear.  The step
claims that for every finite point set `S`

`NonCollinearFor 5 S ↔ every 5-element G ⊆ S has a triple with nonzero orientation determinant`,

where the determinant of `(a, b, c)` is `(b₀-a₀)(c₁-a₁) - (b₁-a₁)(c₀-a₀)`.

Both directions go through the dictionary "collinear = all points on one affine line":

* backward (collinear `A` gives determinant `0` for every triple of `A`): write the collinear set
  as `p = r • v +ᵥ a` using `collinear_iff_of_mem`; then `b - a` and `c - a` are both multiples
  of `v`, so the determinant vanishes by `ring`.
* forward (all determinants vanish gives collinear): fix `a ∈ G` and, if `G` has a second point
  `b`, use the direction `b - a`.  A vanishing determinant of `(a, b, p)` with `b ≠ a` says
  `p - a = r • (b - a)`, which is solved in coordinates: if the first coordinate of `b - a` is
  nonzero take `r = (p₀-a₀)/(b₀-a₀)`, otherwise the first coordinate of `p - a` is forced to be
  `0` and `r = (p₁-a₁)/(b₁-a₁)`.

The two directions of the dictionary are `collinear_of_forall_det_zero` (all determinants vanish
implies collinear) and `det_zero_of_collinear` (collinear implies all determinants vanish); the
coordinate input they share is `exists_smul_of_det_zero`.
-/

open EuclideanGeometry
open scoped Classical


namespace Erdos101Det

/-- Every index of `Fin 2` is the literal `0` or `1`. -/
lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

/-- Coordinate extensionality for `ℝ²`. -/
lemma point_ext {u v : ℝ²} (h : ∀ i, u i = v i) : u = v :=
  WithLp.ofLp_injective 2 (funext h)

/-- In `ℝ²` a vector whose cross product with a nonzero `u` vanishes is a multiple of `u`. -/
lemma exists_smul_of_det_zero {u w : ℝ²} (hu : u ≠ 0)
    (h : u 0 * w 1 - u 1 * w 0 = 0) : ∃ r : ℝ, w = r • u := by
  by_cases h0 : u 0 = 0
  · have hu1 : u 1 ≠ 0 := by
      intro h1
      refine hu (point_ext fun i => ?_)
      obtain rfl | rfl := fin_two_cases i
      · simpa using h0
      · simpa using h1
    have hw0 : w 0 = 0 := by
      have h' : u 1 * w 0 = 0 := by
        have h'' := h
        rw [h0, zero_mul, zero_sub] at h''
        simpa using h''
      exact (mul_eq_zero.mp h').resolve_left hu1
    refine ⟨w 1 / u 1, ?_⟩
    apply point_ext
    intro i
    obtain rfl | rfl := fin_two_cases i
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      simp [h0, hw0]
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      field_simp
  · refine ⟨w 0 / u 0, ?_⟩
    apply point_ext
    intro i
    obtain rfl | rfl := fin_two_cases i
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      field_simp
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h

/-- Three points of a collinear set have vanishing orientation determinant. -/
lemma det_zero_of_collinear {A : Set ℝ²} (hA : Collinear ℝ A) {a b c : ℝ²}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (k := ℝ) (P := ℝ²) ha).1 hA
  obtain ⟨rb, hrb⟩ := hv b hb
  obtain ⟨rc, hrc⟩ := hv c hc
  have hb' : b.ofLp = rb • v.ofLp + a.ofLp := by simpa using congrArg WithLp.ofLp hrb
  have hc' : c.ofLp = rc • v.ofLp + a.ofLp := by simpa using congrArg WithLp.ofLp hrc
  simp only [hb', hc', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A finite point set all of whose triples have vanishing determinant is collinear. -/
lemma collinear_of_forall_det_zero {G : Finset ℝ²}
    (h : ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0) :
    Collinear ℝ (G : Set ℝ²) := by
  rcases G.eq_empty_or_nonempty with hG | ⟨a, ha⟩
  · have hempty : (G : Set ℝ²) = ∅ := by rw [hG]; simp
    rw [hempty]
    exact collinear_empty ℝ ℝ²
  · by_cases hex : ∃ b ∈ G, b ≠ a
    · obtain ⟨b, hb, hba⟩ := hex
      rw [collinear_iff_of_mem (k := ℝ) (P := ℝ²) (show a ∈ (G : Set ℝ²) from by simpa using ha)]
      have hu : b - a ≠ 0 := sub_ne_zero.mpr hba
      have hcross : ∀ p ∈ G, (b - a) 0 * (p - a) 1 - (b - a) 1 * (p - a) 0 = 0 := fun p hp => by
        simpa only [WithLp.ofLp_sub, Pi.sub_apply] using h a ha b hb p hp
      refine ⟨b - a, fun p hp => ?_⟩
      by_cases hpa : p = a
      · subst hpa
        exact ⟨0, by simp⟩
      · obtain ⟨r, hr⟩ := exists_smul_of_det_zero hu (hcross p hp)
        exact ⟨r, by rw [vadd_eq_add, ← hr, sub_add_cancel]⟩
    · push Not at hex
      refine Collinear.subset (fun p hp => ?_) (collinear_singleton ℝ a)
      exact Set.mem_singleton_iff.mpr (hex p hp)

end Erdos101Det

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R16_H2_R3_H2_R1.H1 := by
  intro S
  constructor
  · intro hnc G hG hcard hdet
    have hcoll : Collinear ℝ ((G : Finset ℝ²) : Set ℝ²) := Erdos101Det.collinear_of_forall_det_zero hdet
    refine hnc (G : Set ℝ²) (Finset.coe_subset.mpr hG) (Finset.finite_toSet G) ?_ hcoll
    rw [Set.ncard_coe_finset, hcard]
  · intro h5 A hA hAfin hAncard hcoll
    obtain ⟨G, hG⟩ := Set.Finite.exists_finset_coe hAfin
    have hsub : G ⊆ S := fun x hx => by
      have hxA : x ∈ A := by rw [← hG]; exact hx
      exact hA hxA
    have hcard : G.card = 5 := by rw [← Set.ncard_coe_finset, hG]; exact hAncard
    exact h5 G hsub hcard fun a ha b hb c hc =>
      Erdos101Det.det_zero_of_collinear hcoll (hG ▸ ha) (hG ▸ hb) (hG ▸ hc)
