import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R2
import Mathlib

/-!
Step `Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R3.H3.R2.H1`: on three pairwise disjoint parts, a
triple family that is injective on its spanned line has at most `|Si| * |Sj|` members, for each
of the three pairs of parts.  Each bound is an injection into the corresponding product; the
geometry needed is only that two distinct points of a line span that line.
-/

open EuclideanGeometry

namespace MBimrose101

/-- Any two distinct points of `line[ℝ, p₁, p₂]` span that same line. -/
theorem line_eq_of_mem_pair {p₁ p₂ x y : ℝ²} (hxy : x ≠ y)
    (hx : x ∈ line[ℝ, p₁, p₂]) (hy : y ∈ line[ℝ, p₁, p₂]) :
    line[ℝ, x, y] = line[ℝ, p₁, p₂] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx hy
  rcases hx with ⟨tx, rfl⟩
  rcases hy with ⟨ty, rfl⟩
  have htxy : tx ≠ ty := by
    intro h
    exact hxy (by rw [h])
  have hsub : ty - tx ≠ 0 := sub_ne_zero.mpr (Ne.symm htxy)
  apply le_antisymm
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tx, rfl⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨ty, rfl⟩
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨-tx / (ty - tx), ?_⟩
      ext i
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]
      ring
    · rw [Set.mem_singleton_iff.mp hz, SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(1 - tx) / (ty - tx), ?_⟩
      ext i
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]
      ring

end MBimrose101

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R2.H1 := by
  intro S S1 S2 S3 hdis T' hinj hmem
  obtain ⟨h12, h13, h23⟩ := hdis
  have hline_eq : ∀ (e e' : S × S × S),
      (e.1 : ℝ²) = (e'.1 : ℝ²) → (e.2.1 : ℝ²) = (e'.2.1 : ℝ²) →
      (e.1 : ℝ²) = (e'.1 : ℝ²) := fun _ _ a _ => a
  -- bound 1: inject into S1 ×ˢ S2
  have b12 : T'.card ≤ S1.card * S2.card := by
    have hmaps : ∀ e ∈ T', ((e.1 : ℝ²), (e.2.1 : ℝ²)) ∈ S1 ×ˢ S2 := by
      intro e he
      obtain ⟨h1, h2, -⟩ := hmem e he
      exact Finset.mem_product.mpr ⟨h1, h2⟩
    have hinj' : (T' : Set (S × S × S)).InjOn (fun e => ((e.1 : ℝ²), (e.2.1 : ℝ²))) := by
      intro e he e' he' hpp
      have h1 : (e.1 : ℝ²) = (e'.1 : ℝ²) := congrArg Prod.fst hpp
      have h2 : (e.2.1 : ℝ²) = (e'.2.1 : ℝ²) := congrArg Prod.snd hpp
      have hl : line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (e'.1 : ℝ²), (e'.2.1 : ℝ²)] := by
        rw [h1, h2]
      exact hinj he he' hl
    have := Finset.card_le_card_of_injOn (fun e : S × S × S => ((e.1 : ℝ²), (e.2.1 : ℝ²)))
      hmaps hinj'
    rwa [Finset.card_product] at this
  -- bound 2: inject into S1 ×ˢ S3, using that the third point spans the same line
  have b13 : T'.card ≤ S1.card * S3.card := by
    have hmaps : ∀ e ∈ T', ((e.1 : ℝ²), (e.2.2 : ℝ²)) ∈ S1 ×ˢ S3 := by
      intro e he
      obtain ⟨h1, -, h3, -⟩ := hmem e he
      exact Finset.mem_product.mpr ⟨h1, h3⟩
    have hinj' : (T' : Set (S × S × S)).InjOn (fun e => ((e.1 : ℝ²), (e.2.2 : ℝ²))) := by
      intro e he e' he' hpp
      have h1 : (e.1 : ℝ²) = (e'.1 : ℝ²) := congrArg Prod.fst hpp
      have h3 : (e.2.2 : ℝ²) = (e'.2.2 : ℝ²) := congrArg Prod.snd hpp
      have hne : (e.1 : ℝ²) ≠ (e.2.2 : ℝ²) := by
        obtain ⟨he1, -, he3, -⟩ := hmem e he
        intro h
        exact (Finset.disjoint_left.mp h13) he1 (h ▸ he3)
      have key : ∀ (f : S × S × S), f ∈ T' →
          line[ℝ, (f.1 : ℝ²), (f.2.2 : ℝ²)] = line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)] := by
        intro f hf
        obtain ⟨-, -, -, hfl⟩ := hmem f hf
        have hnf : (f.1 : ℝ²) ≠ (f.2.2 : ℝ²) := by
          obtain ⟨hf1, -, hf3, -⟩ := hmem f hf
          intro h
          exact (Finset.disjoint_left.mp h13) hf1 (h ▸ hf3)
        exact MBimrose101.line_eq_of_mem_pair hnf (left_mem_affineSpan_pair ℝ (f.1 : ℝ²) (f.2.1 : ℝ²)) hfl
      have hl : line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (e'.1 : ℝ²), (e'.2.1 : ℝ²)] := by
        rw [← key e he, ← key e' he', h1, h3]
      exact hinj he he' hl
    have := Finset.card_le_card_of_injOn (fun e : S × S × S => ((e.1 : ℝ²), (e.2.2 : ℝ²)))
      hmaps hinj'
    rwa [Finset.card_product] at this
  -- bound 3: inject into S2 ×ˢ S3
  have b23 : T'.card ≤ S2.card * S3.card := by
    have hmaps : ∀ e ∈ T', ((e.2.1 : ℝ²), (e.2.2 : ℝ²)) ∈ S2 ×ˢ S3 := by
      intro e he
      obtain ⟨-, h2, h3, -⟩ := hmem e he
      exact Finset.mem_product.mpr ⟨h2, h3⟩
    have hinj' : (T' : Set (S × S × S)).InjOn (fun e => ((e.2.1 : ℝ²), (e.2.2 : ℝ²))) := by
      intro e he e' he' hpp
      have h2 : (e.2.1 : ℝ²) = (e'.2.1 : ℝ²) := congrArg Prod.fst hpp
      have h3 : (e.2.2 : ℝ²) = (e'.2.2 : ℝ²) := congrArg Prod.snd hpp
      have key : ∀ (f : S × S × S), f ∈ T' →
          line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)] = line[ℝ, (f.2.1 : ℝ²), (f.2.2 : ℝ²)] := by
        intro f hf
        obtain ⟨-, -, -, hfl⟩ := hmem f hf
        obtain ⟨-, hf2, hf3, -⟩ := hmem f hf
        have hnf : (f.2.1 : ℝ²) ≠ (f.2.2 : ℝ²) := by
          intro h
          exact (Finset.disjoint_left.mp h23) hf2 (h ▸ hf3)
        exact (MBimrose101.line_eq_of_mem_pair hnf
          (right_mem_affineSpan_pair ℝ (f.1 : ℝ²) (f.2.1 : ℝ²)) hfl).symm
      have hl : line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (e'.1 : ℝ²), (e'.2.1 : ℝ²)] := by
        rw [key e he, key e' he', h2, h3]
      exact hinj he he' hl
    have := Finset.card_le_card_of_injOn (fun e : S × S × S => ((e.2.1 : ℝ²), (e.2.2 : ℝ²)))
      hmaps hinj'
    rwa [Finset.card_product] at this
  exact ⟨b12, b13, b23⟩
