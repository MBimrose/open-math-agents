import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1
import Mathlib

/-!
# Iterated doubling: `Δ`-regularization for total colouring

This file proves `H1` of the merged reduction
`TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1` (credit: @Oceanswave):

if every `Δ`-regular finite simple graph with `Δ ≥ 6` has a total colouring with `Δ + 2` colours,
then every finite simple graph with maximum degree `Δ ≥ 6` does.

The argument is the classical iterated-doubling construction. Given `G` of maximum degree `Δ`,
let `D(G)` be the graph on two copies of the vertex set with a perfect matching joining the two
copies of every vertex whose degree is less than `Δ`. Then

* `D(G)` contains a copy of `G`, so a total colouring of `D(G)` restricts to one of `G`;
* every vertex of `D(G)` has degree `deg_G(v) + 1` if `deg_G(v) < Δ`, and `Δ` otherwise;
* hence the minimum degree strictly increases while the maximum degree stays `Δ`, so after at
  most `Δ` rounds the doubling reaches a `Δ`-regular graph.

Total colourability transports along graph embeddings and along the bijections used to move a
graph onto `Fin n`.
-/

open SimpleGraph
open scoped Classical

namespace OMA.TotalColoring.R1H3R1

/- Total colourability transports along graph embeddings. -/

/-- A graph embedding maps vertices into vertices and edges into edges, preserving all
incidences, so a total colouring of the target pulls back to one of the source. -/
theorem totalColorable_of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {n : ℕ} (hc : H.TotalColorable n) : G.TotalColorable n := by
  obtain ⟨c, hcv, hce, hcve⟩ := hc
  have hmem : ∀ (e : G.edgeSet) (v : V),
      f v ∈ ((f.mapEdgeSet e : H.edgeSet) : Sym2 W) ↔ v ∈ (e : Sym2 V) := by
    intro e v
    change f v ∈ Sym2.map f (e : Sym2 V) ↔ v ∈ (e : Sym2 V)
    rw [Sym2.mem_map]
    constructor
    · rintro ⟨a, ha, hfa⟩
      rwa [f.injective hfa] at ha
    · intro hv
      exact ⟨v, hv, rfl⟩
  refine ⟨fun x => match x with
    | Sum.inl v => c (Sum.inl (f v))
    | Sum.inr e => c (Sum.inr (f.mapEdgeSet e)), ?_, ?_, ?_⟩
  · intro u v huv
    exact hcv (f u) (f v) (f.map_adj_iff.mpr huv)
  · intro e g hne hlt
    refine hce (f.mapEdgeSet e) (f.mapEdgeSet g) (fun h => hne (f.mapEdgeSet.injective h)) ?_
    obtain ⟨v, hv1, hv2⟩ := hlt
    exact ⟨f v, (hmem e v).mpr hv1, (hmem g v).mpr hv2⟩
  · intro v e hv
    exact hcve (f v) (f.mapEdgeSet e) ((hmem e v).mpr hv)

/-- The total chromatic number is attained by a total colouring. -/
theorem totalColorable_totalChromaticNumber {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    H.TotalColorable H.totalChromaticNumber := by
  have hne : {n : ℕ | H.TotalColorable n}.Nonempty := ⟨_, H.totalColorable_card_add_card⟩
  have hmem := Nat.sInf_mem (s := {n : ℕ | H.TotalColorable n}) hne
  simpa [SimpleGraph.totalChromaticNumber] using hmem

/-- Total chromatic number is monotone under graph embeddings. -/
theorem totalChromaticNumber_le_of_embedding {V W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] (f : G ↪g H) :
    G.totalChromaticNumber ≤ H.totalChromaticNumber :=
  Nat.sInf_le (totalColorable_of_embedding f (totalColorable_totalChromaticNumber H))

/-- Degrees as sums of adjacency indicators. -/
theorem degree_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.degree v = ∑ x : V, if G.Adj v x then (1 : ℕ) else 0 := by
  have h := SimpleGraph.degree_eq_sum_if_adj (G := G) (R := ℕ) (i := v)
  simpa using h

/-- Degree is preserved by a bijective relabelling `H ↦ H.comap f`. -/
theorem degree_comap_equiv {V W : Type*} [Fintype V] [Fintype W] (f : V ≃ W)
    (H : SimpleGraph W) [DecidableRel H.Adj] (v : V) :
    (H.comap f).degree v = H.degree (f v) := by
  rw [degree_eq_sum (G := H.comap f) (v := v), degree_eq_sum (G := H) (v := f v)]
  exact Equiv.sum_comp f (fun w => if H.Adj (f v) w then (1 : ℕ) else 0)

section Doubling

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two copies of `G` joined by a matching between the copies of the vertices of
degree less than `Δ`. -/
def dbl (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) : SimpleGraph (V ⊕ V) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inl a, Sum.inr b => b = a ∧ G.degree a < Δ
    | Sum.inr a, Sum.inl b => a = b ∧ G.degree b < Δ
    | Sum.inr a, Sum.inr b => G.Adj a b
  symm := ⟨by
    rintro (a | a) (b | b) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (a | a)
    · exact G.irrefl
    · exact G.irrefl⟩

instance dblDecidableRel (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) :
    DecidableRel (dbl G Δ).Adj := fun x y =>
  match x, y with
  | Sum.inl a, Sum.inl b => inferInstanceAs (Decidable (G.Adj a b))
  | Sum.inl a, Sum.inr b => inferInstanceAs (Decidable (b = a ∧ G.degree a < Δ))
  | Sum.inr a, Sum.inl b => inferInstanceAs (Decidable (a = b ∧ G.degree b < Δ))
  | Sum.inr a, Sum.inr b => inferInstanceAs (Decidable (G.Adj a b))

@[simp] theorem dbl_adj_inl_inl {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} {a b : V} : (dbl G Δ).Adj (Sum.inl a) (Sum.inl b) ↔ G.Adj a b := Iff.rfl

@[simp] theorem dbl_adj_inl_inr {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} {a b : V} : (dbl G Δ).Adj (Sum.inl a) (Sum.inr b) ↔ b = a ∧ G.degree a < Δ :=
  Iff.rfl

@[simp] theorem dbl_adj_inr_inl {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} {a b : V} : (dbl G Δ).Adj (Sum.inr a) (Sum.inl b) ↔ a = b ∧ G.degree b < Δ :=
  Iff.rfl

@[simp] theorem dbl_adj_inr_inr {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} {a b : V} : (dbl G Δ).Adj (Sum.inr a) (Sum.inr b) ↔ G.Adj a b := Iff.rfl

/-- The embedding of `G` into its doubling, as the first copy. -/
def dblEmbedding (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) :
    G ↪g dbl G Δ where
  toFun := Sum.inl
  inj' := fun _ _ h => Sum.inl_injective h
  map_rel_iff' := fun {a b} => dbl_adj_inl_inl (G := G) (Δ := Δ) (a := a) (b := b)

/-- The degree of a vertex in the first copy of the doubling. -/
theorem dbl_degree_inl (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (v : V) :
    (dbl G Δ).degree (Sum.inl v) = G.degree v + (if G.degree v < Δ then 1 else 0) := by
  rw [degree_eq_sum (G := dbl G Δ), Fintype.sum_sum_type]
  have h1 : (∑ a : V, if (dbl G Δ).Adj (Sum.inl v) (Sum.inl a) then (1 : ℕ) else 0)
      = G.degree v := by
    simp only [dbl_adj_inl_inl]
    exact (degree_eq_sum (G := G) v).symm
  have h2 : (∑ b : V, if (dbl G Δ).Adj (Sum.inl v) (Sum.inr b) then (1 : ℕ) else 0)
      = if G.degree v < Δ then 1 else 0 := by
    by_cases h : G.degree v < Δ
    · rw [if_pos h]
      have hiff : ∀ b : V, ((dbl G Δ).Adj (Sum.inl v) (Sum.inr b)) ↔ b = v := by
        intro b
        rw [dbl_adj_inl_inr]
        exact ⟨fun hh => hh.1, fun hh => ⟨hh, h⟩⟩
      simp only [hiff]
      simp
    · rw [if_neg h]
      have hz : ∀ b : V, ¬ ((dbl G Δ).Adj (Sum.inl v) (Sum.inr b)) := by
        intro b hb
        rw [dbl_adj_inl_inr] at hb
        exact h hb.2
      simp [hz]
  rw [h1, h2]

/-- The degree of a vertex in the second copy of the doubling. -/
theorem dbl_degree_inr (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (v : V) :
    (dbl G Δ).degree (Sum.inr v) = G.degree v + (if G.degree v < Δ then 1 else 0) := by
  rw [degree_eq_sum (G := dbl G Δ), Fintype.sum_sum_type]
  have h1 : (∑ a : V, if (dbl G Δ).Adj (Sum.inr v) (Sum.inl a) then (1 : ℕ) else 0)
      = if G.degree v < Δ then 1 else 0 := by
    by_cases h : G.degree v < Δ
    · rw [if_pos h]
      have hiff : ∀ a : V, ((dbl G Δ).Adj (Sum.inr v) (Sum.inl a)) ↔ a = v := by
        intro a
        rw [dbl_adj_inr_inl]
        exact ⟨fun hh => hh.1.symm, fun hh => ⟨hh.symm, by rw [hh]; exact h⟩⟩
      simp only [hiff]
      simp
    · rw [if_neg h]
      have hz : ∀ a : V, ¬ ((dbl G Δ).Adj (Sum.inr v) (Sum.inl a)) := by
        intro a ha
        rw [dbl_adj_inr_inl] at ha
        obtain ⟨hva, hda⟩ := ha
        subst hva
        exact h hda
      simp [hz]
  have h2 : (∑ b : V, if (dbl G Δ).Adj (Sum.inr v) (Sum.inr b) then (1 : ℕ) else 0)
      = G.degree v := by
    simp only [dbl_adj_inr_inr]
    exact (degree_eq_sum (G := G) v).symm
  rw [h1, h2, Nat.add_comm]

end Doubling

/- The regular case. -/

/-- A `Δ`-regular graph on an arbitrary finite vertex type is isomorphic to one on `Fin n`,
so the hypothesis about regular graphs on `Fin n` applies to it. -/
theorem regular_bound
    (hreg : ∀ (n Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      6 ≤ Δ → (∀ v, G.degree v = Δ) → G.totalChromaticNumber ≤ Δ + 2)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (h6 : 6 ≤ Δ) (hdeg : ∀ v, G.degree v = Δ) :
    G.totalChromaticNumber ≤ Δ + 2 := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hHdeg : ∀ x, (G.comap e.symm).degree x = Δ := by
    intro x
    exact (degree_comap_equiv e.symm G x).trans (hdeg _)
  have hH : (G.comap e.symm).totalChromaticNumber ≤ Δ + 2 :=
    hreg (Fintype.card V) Δ (G.comap e.symm) h6 hHdeg
  have hle : G.totalChromaticNumber ≤ (G.comap e.symm).totalChromaticNumber := by
    refine totalChromaticNumber_le_of_embedding (G := G) (H := G.comap e.symm) ?_
    exact
      { toFun := e
        inj' := e.injective
        map_rel_iff' := fun {a b} => by simp [SimpleGraph.comap_adj] }
  exact le_trans hle hH

/- Iterated doubling. -/

/-- If every vertex has degree at least `Δ - k`, then `Δ + 2` colours suffice. An induction
on `k`: at stage `k` either the graph is `Δ`-regular (apply the hypothesis about regular graphs)
or one round of doubling strictly increases the minimum degree while keeping the maximum degree
at `Δ`. -/
theorem aux
    (hreg : ∀ (n Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      6 ≤ Δ → (∀ v, G.degree v = Δ) → G.totalChromaticNumber ≤ Δ + 2) :
    ∀ (k : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (Δ : ℕ), 6 ≤ Δ → G.maxDegree ≤ Δ → (∀ v, Δ ≤ k + G.degree v) →
      G.totalChromaticNumber ≤ Δ + 2 := by
  intro k
  induction k with
  | zero =>
    intro V _ _ G _ Δ h6 hmax hdeg
    refine regular_bound hreg G Δ h6 ?_
    intro v
    have h1 : G.degree v ≤ Δ := le_trans (G.degree_le_maxDegree v) hmax
    have h2 : Δ ≤ G.degree v := by have := hdeg v; omega
    omega
  | succ k ih =>
    intro V _ _ G _ Δ h6 hmax hdeg
    by_cases hcase : ∀ v, G.degree v = Δ
    · exact regular_bound hreg G Δ h6 hcase
    · have hDmax : (dbl G Δ).maxDegree ≤ Δ := by
        refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ ?_
        rintro (v | v)
        · rw [dbl_degree_inl]
          have hv : G.degree v ≤ Δ := le_trans (G.degree_le_maxDegree v) hmax
          by_cases h : G.degree v < Δ
          · rw [if_pos h]; omega
          · rw [if_neg h]; omega
        · rw [dbl_degree_inr]
          have hv : G.degree v ≤ Δ := le_trans (G.degree_le_maxDegree v) hmax
          by_cases h : G.degree v < Δ
          · rw [if_pos h]; omega
          · rw [if_neg h]; omega
      have hDdeg : ∀ x, Δ ≤ k + (dbl G Δ).degree x := by
        rintro (v | v)
        · rw [dbl_degree_inl]
          have hv := hdeg v
          by_cases h : G.degree v < Δ
          · rw [if_pos h]; omega
          · rw [if_neg h]; omega
        · rw [dbl_degree_inr]
          have hv := hdeg v
          by_cases h : G.degree v < Δ
          · rw [if_pos h]; omega
          · rw [if_neg h]; omega
      have hIH : (dbl G Δ).totalChromaticNumber ≤ Δ + 2 := ih (dbl G Δ) Δ h6 hDmax hDdeg
      exact le_trans (totalChromaticNumber_le_of_embedding (dblEmbedding G Δ)) hIH

end OMA.TotalColoring.R1H3R1

theorem OMA.solution :
    OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1.H1 := by
  intro hreg V _ _ G _ h6
  exact OMA.TotalColoring.R1H3R1.aux hreg (G.maxDegree) G (G.maxDegree) h6 (le_refl _)
    (fun _ => by omega)
