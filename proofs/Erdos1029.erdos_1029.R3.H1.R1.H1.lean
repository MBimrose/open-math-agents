import OMAReductions.R_Erdos1029_erdos_1029_R3_H1_R1

/-!
# Proof of step Erdos1029.erdos_1029.R3.H1.R1.H1

The hypothesis `H1` of the merged reduction `Erdos1029.erdos_1029.R3.H1.R1`: the sInf
minimality of `classicalRamsey` (part 1) and the asymmetric alteration counting bound (part 2).
Both are classical counting facts; `H2` of that reduction, not `H1`, is the open core.
-/

-- Step Erdos1029.erdos_1029.R3.H1.R1.H1: hypothesis H1 of reduction Erdos1029.erdos_1029.R3.H1.R1
-- Part (1) is the sInf minimality of the classical Ramsey number: R(a,a) is attained and
-- R(a,a) - 1 vertices admit a (K_a,K_a)-free witness graph. Part (2) is the asymmetric
-- alteration / deletion counting bound: a graph on M vertices whose red a-cliques and blue
-- b-cliques total at most B satisfies M - B < R(a,b). Both are standard (Erdos-Szekeres 1935;
-- Graham-Rothschild-Spencer, Ramsey Theory, counting form); neither is the open core, and the
-- merged reduction main consumes exactly these two facts.

open Finset SimpleGraph
open scoped Classical

lemma erdos1029_sInf_diag (a : ℕ) :
    SimpleGraph.classicalRamsey a a =
      sInf {m | ∀ G : SimpleGraph (Fin m), ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree a)} := by
  simp only [SimpleGraph.classicalRamsey, SimpleGraph.graphRamsey, not_and_or,
    SimpleGraph.not_cliqueFree_iff_top_isContained]

lemma erdos1029_sInf_off (a b : ℕ) :
    SimpleGraph.classicalRamsey a b =
      sInf {m | ∀ G : SimpleGraph (Fin m), ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree b)} := by
  simp only [SimpleGraph.classicalRamsey, SimpleGraph.graphRamsey, not_and_or,
    SimpleGraph.not_cliqueFree_iff_top_isContained]

/-- Upward closure of the sInf defining set: the property of being free on `m` vertices
propagates to larger vertex sets by restriction. -/
lemma erdos1029_not_free_of_le {m n a b : ℕ} (hmn : m ≤ n)
    (hm : ∀ G : SimpleGraph (Fin m), ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree b)) :
    ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree b) := by
  intro G hG
  let e : Fin m ↪ Fin n := Fin.castLEEmb hmn
  let H := G.comap e
  let f : H ↪g G := SimpleGraph.Embedding.comap e G
  exact hm H ⟨hG.1.comap f.isContained, hG.2.comap f.complEquiv.isContained⟩

lemma erdos1029_diag_mem (a : ℕ) :
    SimpleGraph.classicalRamsey a a ∈
      {m | ∀ G : SimpleGraph (Fin m), ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree a)} := by
  have heq := erdos1029_sInf_diag a
  refine heq ▸ Nat.sInf_mem ⟨_, OMA.R_Erdos1029_erdos_1029_R3.forcesClique_choose a⟩

lemma erdos1029_off_mem (a b : ℕ) :
    SimpleGraph.classicalRamsey a b ∈
      {m | ∀ G : SimpleGraph (Fin m), ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree b)} := by
  have heq := erdos1029_sInf_off a b
  refine heq ▸ Nat.sInf_mem ⟨SimpleGraph.classicalRamsey (a + b) (a + b), ?_⟩
  have hdiag := erdos1029_diag_mem (a + b)
  intro G hG
  exact hdiag G ⟨hG.1.mono (by omega), hG.2.mono (by omega)⟩

/-- Off-diagonal minimality: a free graph on `n` vertices forces `n < R(a,b)`. -/
lemma erdos1029_lt_classicalRamsey_off {n a b : ℕ}
    (hG : ∃ G : SimpleGraph (Fin n), G.CliqueFree a ∧ Gᶜ.CliqueFree b) :
    n < SimpleGraph.classicalRamsey a b := by
  have hmem := erdos1029_off_mem a b
  by_contra hle
  push Not at hle
  obtain ⟨G, hG1, hG2⟩ := hG
  exact erdos1029_not_free_of_le hle (fun H => hmem H) G ⟨hG1, hG2⟩

/-- Diagonal minimality witness: `1 ≤ R(a,a)` and a free graph on `R(a,a) - 1` vertices. -/
lemma erdos1029_diag_witness (a : ℕ) (ha : 1 ≤ a) :
    1 ≤ SimpleGraph.classicalRamsey a a ∧
      ∃ H : SimpleGraph (Fin (SimpleGraph.classicalRamsey a a - 1)),
        H.CliqueFree a ∧ Hᶜ.CliqueFree a := by
  have hle : a ≤ SimpleGraph.classicalRamsey a a :=
    OMA.R_Erdos1029_erdos_1029_R3.le_classicalRamsey_diag ha
  have hpos : 1 ≤ SimpleGraph.classicalRamsey a a := le_trans ha hle
  refine ⟨hpos, ?_⟩
  have heq := erdos1029_sInf_diag a
  have hnot : SimpleGraph.classicalRamsey a a - 1 ∉
      {m | ∀ G : SimpleGraph (Fin m), ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree a)} := by
    intro hm
    have h1 : sInf {m | ∀ G : SimpleGraph (Fin m), ¬ (G.CliqueFree a ∧ Gᶜ.CliqueFree a)} ≤
        SimpleGraph.classicalRamsey a a - 1 := Nat.sInf_le hm
    rw [← heq] at h1
    omega
  simpa only [Set.mem_ofPred_eq, not_forall, not_not] using hnot

/-- Asymmetric alteration bound: at most `B` red `a`-cliques and blue `b`-cliques force
`M - B < R(a,b)`. The proof builds a hitting set `D` of at most `B` vertices, one from each
monochromatic set, and applies the off-diagonal minimality to the graph induced on `Dᶜ`. -/
lemma erdos1029_alteration_bound (M B a b : ℕ) (G : SimpleGraph (Fin M)) (ha : 1 ≤ a)
    (hb : 1 ≤ b)
    (hbad :
      (((Finset.univ : Finset (Fin M)).powersetCard a).filter
          (fun S : Finset (Fin M) => G.IsClique (S : Set (Fin M)))).card +
      (((Finset.univ : Finset (Fin M)).powersetCard b).filter
          (fun S : Finset (Fin M) => Gᶜ.IsClique (S : Set (Fin M)))).card ≤ B) :
    M - B < SimpleGraph.classicalRamsey a b := by
  classical
  let A : Finset (Finset (Fin M)) := ((Finset.univ : Finset (Fin M)).powersetCard a).filter
    (fun S : Finset (Fin M) => G.IsClique (S : Set (Fin M)))
  let Bf : Finset (Finset (Fin M)) := ((Finset.univ : Finset (Fin M)).powersetCard b).filter
    (fun S : Finset (Fin M) => Gᶜ.IsClique (S : Set (Fin M)))
  have hAne : ∀ S ∈ A, S.Nonempty := by
    intro S hS
    have hcard : S.card = a := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    exact Finset.card_pos.mp (by omega)
  have hBne : ∀ S ∈ Bf, S.Nonempty := by
    intro S hS
    have hcard : S.card = b := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    exact Finset.card_pos.mp (by omega)
  let fA : {S // S ∈ A} → Fin M := fun S => Classical.choose (hAne S.1 S.2)
  have fA_mem : ∀ S : {S // S ∈ A}, fA S ∈ S.1 :=
    fun S => Classical.choose_spec (hAne S.1 S.2)
  let fB : {S // S ∈ Bf} → Fin M := fun S => Classical.choose (hBne S.1 S.2)
  have fB_mem : ∀ S : {S // S ∈ Bf}, fB S ∈ S.1 :=
    fun S => Classical.choose_spec (hBne S.1 S.2)
  let D : Finset (Fin M) := A.attach.image fA ∪ Bf.attach.image fB
  have hDcard : D.card ≤ B := by
    have h1 : D.card ≤ (A.attach.image fA).card + (Bf.attach.image fB).card :=
      Finset.card_union_le _ _
    have h2 : (A.attach.image fA).card ≤ A.attach.card := Finset.card_image_le
    have h3 : (Bf.attach.image fB).card ≤ Bf.attach.card := Finset.card_image_le
    have h4 : A.attach.card = A.card := Finset.card_attach
    have h5 : Bf.attach.card = Bf.card := Finset.card_attach
    have hbad' : A.card + Bf.card ≤ B := hbad
    omega
  have hhitA : ∀ S ∈ A, (S ∩ D).Nonempty := by
    intro S hS
    refine ⟨fA ⟨S, hS⟩, Finset.mem_inter.mpr ⟨fA_mem ⟨S, hS⟩, ?_⟩⟩
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨S, hS⟩, Finset.mem_attach _ _, rfl⟩)
  have hhitB : ∀ S ∈ Bf, (S ∩ D).Nonempty := by
    intro S hS
    refine ⟨fB ⟨S, hS⟩, Finset.mem_inter.mpr ⟨fB_mem ⟨S, hS⟩, ?_⟩⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨S, hS⟩, Finset.mem_attach _ _, rfl⟩)
  have hfreeA : G.CliqueFreeOn (↑(Dᶜ) : Set (Fin M)) a := by
    intro t hts ht
    have htA : t ∈ A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht.card_eq⟩, ?_⟩
      exact ht.isClique
    obtain ⟨v, hv⟩ := hhitA t htA
    obtain ⟨hvt, hvD⟩ := Finset.mem_inter.mp hv
    have hv : v ∈ (Dᶜ : Finset (Fin M)) := hts hvt
    exact (Finset.mem_compl.mp hv) hvD
  have hfreeB : Gᶜ.CliqueFreeOn (↑(Dᶜ) : Set (Fin M)) b := by
    intro t hts ht
    have htB : t ∈ Bf := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht.card_eq⟩, ?_⟩
      exact ht.isClique
    obtain ⟨v, hv⟩ := hhitB t htB
    obtain ⟨hvt, hvD⟩ := Finset.mem_inter.mp hv
    have hv : v ∈ (Dᶜ : Finset (Fin M)) := hts hvt
    exact (Finset.mem_compl.mp hv) hvD
  have hcompl : ((G.induce (↑(Dᶜ) : Set (Fin M)))ᶜ) =
      Gᶜ.induce (↑(Dᶜ) : Set (Fin M)) := by
    ext u v
    simp only [SimpleGraph.compl_adj, SimpleGraph.induce_adj]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (Subtype.ext h), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (congrArg Subtype.val h), h2⟩
  have hind : (G.induce (↑(Dᶜ) : Set (Fin M))).CliqueFree a ∧
      ((G.induce (↑(Dᶜ) : Set (Fin M)))ᶜ).CliqueFree b := by
    have h1 : (G.induce (↑(Dᶜ) : Set (Fin M))).CliqueFree a :=
      (SimpleGraph.cliqueFree_induce_iff G _ a).mpr hfreeA
    have h2 : ((G.induce (↑(Dᶜ) : Set (Fin M)))ᶜ).CliqueFree b := by
      rw [hcompl]
      exact (SimpleGraph.cliqueFree_induce_iff (Gᶜ) _ b).mpr hfreeB
    exact ⟨h1, h2⟩
  let emb : Fin (Dᶜ : Finset (Fin M)).card ↪ (↑(Dᶜ) : Set (Fin M)) :=
    (Dᶜ).equivFin.symm.toEmbedding
  let G' : SimpleGraph (Fin (Dᶜ : Finset (Fin M)).card) :=
    (G.induce (↑(Dᶜ) : Set (Fin M))).comap emb
  have hG' : G'.CliqueFree a ∧ G'ᶜ.CliqueFree b := by
    let f : G' ↪g (G.induce (↑(Dᶜ) : Set (Fin M))) :=
      SimpleGraph.Embedding.comap emb _
    exact ⟨hind.1.comap f.isContained, hind.2.comap f.complEquiv.isContained⟩
  have hlt := erdos1029_lt_classicalRamsey_off (n := (Dᶜ : Finset (Fin M)).card)
    (a := a) (b := b) ⟨G', hG'⟩
  have hcard : (Dᶜ : Finset (Fin M)).card = M - D.card := by
    rw [Finset.card_compl]
    simp
  have hle' : M - B ≤ (Dᶜ : Finset (Fin M)).card := by
    rw [hcard]
    exact Nat.sub_le_sub_left hDcard M
  omega

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R3_H1_R1.H1 := by
  constructor
  · intro a ha
    exact erdos1029_diag_witness a ha
  · intro M B a b G ha hb hbad
    exact erdos1029_alteration_bound M B a b G ha hb hbad
