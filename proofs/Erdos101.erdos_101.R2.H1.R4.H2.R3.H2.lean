import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R3
import Mathlib

/-!
# `Erdos101.erdos_101.R2.H1.R4.H2.R3.H2`

Pure pigeonhole over the `m^3` index triples `Fin m × Fin m × Fin m`.

Every `e ∈ U` carries at least one triple `(i,j,k)` with `P e i j k`; fix one witness triple per `e`
(classical choice) and let `W` be a heaviest fibre of the resulting map `U → Fin m × Fin m × Fin m`.
Since the image has at most `m^3` points, `|W| ≥ |U| / m^3 ≥ δ|V|^2 / m^3`, so
`η := δ / ((m:ℝ)^3 + 1)` works. The case `m = 0` is impossible: `Fin 0` has no term, hence
`U = ∅`, contradicting `0 < δ|V|^2 ≤ |U|`.
-/

namespace Erdos101H2Pigeonhole

open EuclideanGeometry
open scoped Classical

/-- Pigeonhole over the `m^3` index triples. -/
theorem main (m : ℕ) (δ : ℝ) (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧
    ∀ (V : Finset ℝ²) (U : Finset (V × V × V))
      (P : (V × V × V) → Fin m → Fin m → Fin m → Prop),
      0 < V.card → δ * (V.card : ℝ)^2 ≤ U.card →
      (∀ e ∈ U, ∃ i j k, P e i j k) →
      ∃ i j k, ∃ W ⊆ U, η * (V.card : ℝ)^2 ≤ W.card ∧ ∀ e ∈ W, P e i j k := by
  refine ⟨δ / ((m : ℝ) ^ 3 + 1), by positivity, ?_⟩
  intro V U P hV hU hwit
  rcases Nat.eq_zero_or_pos m with hm | hm
  · -- `m = 0`: the hypothesis on `U` is contradictory
    subst hm
    have hUe : U = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨i, -, -⟩ := hwit e he
      exact Fin.elim0 i
    rw [hUe] at hU
    simp only [Finset.card_empty, Nat.cast_zero] at hU
    have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV
    have hpos : 0 < δ * (V.card : ℝ) ^ 2 := by positivity
    exact absurd hpos (not_lt.mpr hU)
  · -- `m ≥ 1`: pigeonhole over the `m^3` triples
    haveI : Inhabited (Fin m × Fin m × Fin m) :=
      ⟨(⟨0, hm⟩, ⟨0, hm⟩, ⟨0, hm⟩)⟩
    have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV
    have hXpos : (0 : ℝ) < (V.card : ℝ) ^ 2 := by positivity
    have hδX : 0 < δ * (V.card : ℝ) ^ 2 := by positivity
    have hUpos : 0 < U.card := by
      have h : (0 : ℝ) < (U.card : ℝ) := lt_of_lt_of_le hδX hU
      exact_mod_cast h
    -- repackage the nested existential as a single triple
    have aux : ∀ e ∈ U, ∃ p : Fin m × Fin m × Fin m, P e p.1 p.2.1 p.2.2 := by
      intro e he
      obtain ⟨i, j, k, hP⟩ := hwit e he
      exact ⟨(i, j, k), hP⟩
    -- one witness triple per element of `U`
    set f : (V × V × V) → Fin m × Fin m × Fin m :=
      fun e => if h : e ∈ U then Classical.choose (aux e h) else default with hf
    have hspec : ∀ e (he : e ∈ U), P e (f e).1 (f e).2.1 (f e).2.2 := by
      intro e he
      have hfe : f e = Classical.choose (aux e he) := by
        simp only [hf]
        exact dif_pos he
      rw [hfe]
      exact Classical.choose_spec (aux e he)
    -- the image of `f` has at most `m^3` elements
    have himg : (U.image f).card ≤ m * (m * m) := by
      have h1 : (U.image f).card ≤ Fintype.card (Fin m × Fin m × Fin m) := Finset.card_le_univ _
      simpa only [Fintype.card_prod, Fintype.card_fin] using h1
    have himgR : ((U.image f).card : ℝ) ≤ (m : ℝ) ^ 3 := by
      have h3 : ((U.image f).card : ℝ) ≤ ((m * (m * m) : ℕ) : ℝ) := by exact_mod_cast himg
      calc ((U.image f).card : ℝ) ≤ ((m * (m * m) : ℕ) : ℝ) := h3
        _ = (m : ℝ) ^ 3 := by push_cast; ring
    have hM1 : (0 : ℝ) < (m : ℝ) ^ 3 + 1 := by positivity
    -- weighted pigeonhole inequality: `#(image) • η' ≤ |U|`
    have hb : (U.image f).card • (δ * (V.card : ℝ) ^ 2 / ((m : ℝ) ^ 3 + 1)) ≤
        ∑ _x ∈ U, (1 : ℝ) := by
      have hsum : ∑ _x ∈ U, (1 : ℝ) = (U.card : ℝ) := by simp
      have hl : (U.image f).card • (δ * (V.card : ℝ) ^ 2 / ((m : ℝ) ^ 3 + 1)) =
          ((U.image f).card : ℝ) * (δ * (V.card : ℝ) ^ 2 / ((m : ℝ) ^ 3 + 1)) :=
        nsmul_eq_mul _ _
      rw [hsum, hl]
      have h1 : ((U.image f).card : ℝ) * (δ * (V.card : ℝ) ^ 2 / ((m : ℝ) ^ 3 + 1)) ≤
          (m : ℝ) ^ 3 * (δ * (V.card : ℝ) ^ 2 / ((m : ℝ) ^ 3 + 1)) :=
        mul_le_mul_of_nonneg_right himgR (by positivity)
      have h2 : (m : ℝ) ^ 3 * (δ * (V.card : ℝ) ^ 2 / ((m : ℝ) ^ 3 + 1)) ≤
          δ * (V.card : ℝ) ^ 2 := by
        rw [mul_div_assoc', div_le_iff₀ hM1]
        nlinarith [hδX.le]
      linarith [hU]
    obtain ⟨y, hy, hfib⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
      (s := U) (t := U.image f) (f := f) (w := fun _ => (1 : ℝ))
      (fun a ha => Finset.mem_image_of_mem f ha) ((Finset.card_pos.mp hUpos).image f) hb
    refine ⟨y.1, y.2.1, y.2.2, U.filter (fun e => f e = y), Finset.filter_subset _ _, ?_, ?_⟩
    · have hcard : ((U.filter (fun e => f e = y)).card : ℝ) = ∑ x ∈ U with f x = y, (1 : ℝ) := by
        simp
      have heta : δ / ((m : ℝ) ^ 3 + 1) * (V.card : ℝ) ^ 2 =
          δ * (V.card : ℝ) ^ 2 / ((m : ℝ) ^ 3 + 1) := by
        ring
      rw [hcard, heta]
      exact hfib
    · intro e he
      obtain ⟨heU, hye⟩ := Finset.mem_filter.mp he
      rw [← hye]
      exact hspec e heU

end Erdos101H2Pigeonhole

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R3.H2 :=
  Erdos101H2Pigeonhole.main
