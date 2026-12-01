import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R2

/-!
# A random three-colouring makes a positive fraction of companion triples rainbow

For a family of three-point companion sets, a uniformly random three-colouring of the points
makes any fixed triple rainbow with probability `2/9`.  Averaging over all colourings (first
moment method) and linearity of expectation give a single colouring `c` for which

  `2 * (#I * D) <= 9 * sum_{i in I} #{T in F i | (T.image c).card = 3}`,

i.e. the colouring keeps at least a `2/9` fraction of the triples rainbow.  The counting of the
ranbow colourings of one triple is done through a fibre decomposition of the function space.

This is the first hypothesis of `Erdos101.erdos_101.R5.H2.R5.H2.R1.H2.R2`.
-/

open Finset

namespace OMA.RainbowAveraging



open Finset


variable {X : Type*}

/-- Colourings of `X` that restrict to a given function on `S`. -/
noncomputable def fibreEquiv [Fintype X] [DecidableEq X] {β : Type*} (S : Finset X) (f : ↥S → β) :
    {g : X → β // ∀ x : ↥S, g x.1 = f x} ≃ (↥(Sᶜ) → β) where
  toFun g := fun x => g.1 x.1
  invFun h := ⟨fun x => if hx : x ∈ S then f ⟨x, hx⟩ else h ⟨x, Finset.mem_compl.mpr hx⟩,
    fun x => by
      have hx : (x : X) ∈ S := x.2
      simp only [dif_pos hx]⟩
  left_inv g := by
    refine Subtype.ext (funext fun x => ?_)
    show (if hx : x ∈ S then f ⟨x, hx⟩ else g.1 x) = g.1 x
    by_cases hx : x ∈ S
    · simp only [dif_pos hx]; exact (g.2 ⟨x, hx⟩).symm
    · simp only [dif_neg hx]
  right_inv h := by
    funext x
    have hx : (x : X) ∉ S := Finset.mem_compl.mp x.2
    show (if hh : (x : X) ∈ S then f ⟨x, hh⟩ else h ⟨x, _⟩) = h x
    simp only [dif_neg hx]

theorem card_fibre [Fintype X] [DecidableEq X] {β : Type*} [Fintype β] [DecidableEq β]
    (S : Finset X) (f : ↥S → β) :
    Fintype.card {g : X → β // ∀ x : ↥S, g x.1 = f x} = Fintype.card β ^ (Sᶜ).card := by
  classical
  rw [Fintype.card_congr (fibreEquiv S f), Fintype.card_fun, Fintype.card_coe]

/-- A triple is rainbow-coloured iff the colouring is injective on it. -/
theorem rainbow_iff_inj [DecidableEq X] [DecidableEq β] (T : Finset X) (hT : T.card = 3) (c : X → β) :
    (T.image c).card = 3 ↔ Function.Injective (fun x : ↥T => c x.1) := by
  have h1 : (T.image c).card = 3 ↔ Set.InjOn c ↑T := by
    rw [← hT, Finset.card_image_iff]
  rw [h1, Set.injOn_iff_injective]
  rfl

/-- The number of rainbow colourings of a three-point set. -/
theorem card_rainbow [Fintype X] [DecidableEq X] (T : Finset X) (hT : T.card = 3) :
    (Finset.univ.filter (fun c : X → Fin 3 => (T.image c).card = 3)).card
      = 6 * 3 ^ (Tᶜ).card := by
  classical
  set r : (X → Fin 3) → (↥T → Fin 3) := fun c x => c x.1 with hr
  have hstep : ∀ b : ↥T → Fin 3,
      {a ∈ (Finset.univ.filter (fun c : X → Fin 3 => (T.image c).card = 3)) | r a = b}.card
        = if Function.Injective b then 3 ^ (Tᶜ).card else 0 := by
    intro b
    by_cases hb : Function.Injective b
    · rw [if_pos hb]
      have hset : {a ∈ (Finset.univ.filter (fun c : X → Fin 3 => (T.image c).card = 3)) | r a = b}
          = Finset.univ.filter (fun c : X → Fin 3 => ∀ x : ↥T, c x.1 = b x) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨-, hf⟩ x
          exact congrFun hf x
        · intro h
          refine ⟨?_, funext h⟩
          rw [rainbow_iff_inj T hT]
          intro x y hxy
          refine hb ?_
          rw [← h x, ← h y]
          exact hxy
      rw [hset, ← Fintype.card_of_subtype
        (p := fun c : X → Fin 3 => ∀ x : ↥T, c x.1 = b x)
        (Finset.univ.filter (fun c : X → Fin 3 => ∀ x : ↥T, c x.1 = b x)) (by simp),
        card_fibre, Fintype.card_fin]
    · rw [if_neg hb, Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
      rintro ⟨c, hc⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨hr, hf⟩ := hc
      exact hb (hf ▸ (rainbow_iff_inj T hT c).mp hr)
  rw [Finset.card_eq_sum_card_fiberwise (f := r) (t := Finset.univ) (H := by simp)]
  simp only [hstep]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  -- card of injective colourings of T
  have hinj6 : (Finset.univ.filter (fun b : ↥T → Fin 3 => Function.Injective b)).card = 6 := by
    rw [← Fintype.card_of_subtype (p := fun b : ↥T → Fin 3 => Function.Injective b)
      (Finset.univ.filter (fun b : ↥T → Fin 3 => Function.Injective b)) (by simp)]
    rw [Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_coe, hT]
    decide
  rw [hinj6]



/-- The number of rainbow colourings of a three-point set, multiplied out. -/
theorem nine_mul_card_rainbow [Fintype X] [DecidableEq X] (T : Finset X) (hT : T.card = 3) :
    9 * (Finset.univ.filter (fun c : X → Fin 3 => (T.image c).card = 3)).card
      = 2 * 3 ^ Fintype.card X := by
  have hc : (Tᶜ).card + 3 = Fintype.card X := by
    rw [← hT]; exact Finset.card_compl_add_card T
  rw [card_rainbow T hT, ← hc, pow_add]
  ring

/-- First-moment averaging: some colouring makes at least a `2/9` fraction of the triples
rainbow. -/
theorem key_avg {ι : Type} [Fintype X] [DecidableEq X]
    (I : Finset ι) (G : ι → Finset (Finset X)) (D : ℕ)
    (hcard : ∀ i ∈ I, D ≤ (G i).card)
    (h3 : ∀ i ∈ I, ∀ T ∈ G i, T.card = 3) :
    ∃ c : X → Fin 3, 2 * (I.card * D) ≤
      9 * ∑ i ∈ I, ((G i).filter (fun T => (T.image c).card = 3)).card := by
  classical
  by_cases hI : I.card * D = 0
  · exact ⟨fun _ => 0, by simp [hI]⟩
  set K := I.card * D with hK
  have hKpos : 0 < K := Nat.pos_of_ne_zero hI
  -- rewrite each per-colouring count as a sum of indicators
  have hA : ∀ c : X → Fin 3,
      (∑ i ∈ I, ((G i).filter (fun T => (T.image c).card = 3)).card)
        = ∑ i ∈ I, ∑ T ∈ G i, (if (T.image c).card = 3 then 1 else 0) := by
    intro c
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.card_filter]
  -- swap the sums
  have hB : (∑ c : X → Fin 3, ∑ i ∈ I, ∑ T ∈ G i, (if (T.image c).card = 3 then 1 else 0))
      = ∑ i ∈ I, ∑ T ∈ G i, ∑ c : X → Fin 3, (if (T.image c).card = 3 then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
  -- the per-triple identity
  have hC : ∀ i ∈ I, ∀ T ∈ G i,
      9 * (∑ c : X → Fin 3, (if (T.image c).card = 3 then 1 else 0)) = 2 * 3 ^ Fintype.card X := by
    intro i hi T hT
    have h := nine_mul_card_rainbow T (h3 i hi T hT)
    rwa [Finset.card_filter] at h
  have hS : 9 * (∑ c : X → Fin 3, ∑ i ∈ I, ((G i).filter (fun T => (T.image c).card = 3)).card)
      = (∑ i ∈ I, (G i).card) * (2 * 3 ^ Fintype.card X) := by
    calc 9 * (∑ c : X → Fin 3, ∑ i ∈ I, ((G i).filter (fun T => (T.image c).card = 3)).card)
        = 9 * (∑ c : X → Fin 3, ∑ i ∈ I, ∑ T ∈ G i,
            (if (T.image c).card = 3 then 1 else 0)) := by
          rw [Finset.sum_congr rfl (fun c _ => hA c)]
      _ = 9 * (∑ i ∈ I, ∑ T ∈ G i, ∑ c : X → Fin 3,
            (if (T.image c).card = 3 then 1 else 0)) := by rw [hB]
      _ = ∑ i ∈ I, ∑ T ∈ G i, 9 * (∑ c : X → Fin 3,
            (if (T.image c).card = 3 then 1 else 0)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ i ∈ I, ∑ T ∈ G i, 2 * 3 ^ Fintype.card X := by
          refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun T hT => hC i hi T hT))
      _ = ∑ i ∈ I, (G i).card * (2 * 3 ^ Fintype.card X) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_const, smul_eq_mul]
      _ = (∑ i ∈ I, (G i).card) * (2 * 3 ^ Fintype.card X) := by rw [Finset.sum_mul]
  have hKle : K ≤ ∑ i ∈ I, (G i).card := by
    have h := Finset.sum_le_sum hcard
    rwa [Finset.sum_const, smul_eq_mul] at h
  -- pigeonhole
  by_contra! hcon
  have hle : 9 * (∑ c : X → Fin 3, ∑ i ∈ I, ((G i).filter (fun T => (T.image c).card = 3)).card)
      ≤ 3 ^ Fintype.card X * (2 * K - 1) := by
    have h1 : ∑ c : X → Fin 3, 9 * (∑ i ∈ I, ((G i).filter (fun T => (T.image c).card = 3)).card)
        ≤ ∑ c : X → Fin 3, (2 * K - 1) := by
      refine Finset.sum_le_sum (fun c _ => ?_)
      have := hcon c
      omega
    calc 9 * (∑ c : X → Fin 3, ∑ i ∈ I, ((G i).filter (fun T => (T.image c).card = 3)).card)
        = ∑ c : X → Fin 3, 9 * (∑ i ∈ I, ((G i).filter (fun T => (T.image c).card = 3)).card) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ c : X → Fin 3, (2 * K - 1) := h1
      _ = 3 ^ Fintype.card X * (2 * K - 1) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hge : 3 ^ Fintype.card X * (2 * K) ≤
      9 * (∑ c : X → Fin 3, ∑ i ∈ I, ((G i).filter (fun T => (T.image c).card = 3)).card) := by
    rw [hS]
    have h2 : K * (2 * 3 ^ Fintype.card X)
        ≤ (∑ i ∈ I, (G i).card) * (2 * 3 ^ Fintype.card X) :=
      Nat.mul_le_mul_right _ hKle
    calc 3 ^ Fintype.card X * (2 * K) = K * (2 * 3 ^ Fintype.card X) := by ring
      _ ≤ _ := h2
  have hlt : 3 ^ Fintype.card X * (2 * K - 1) < 3 ^ Fintype.card X * (2 * K) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by norm_num) _)
  exact absurd (le_trans hge hle) (not_le.mpr hlt)



variable {α : Type*}

/-- Recovering a set from the filtered `attach` of a superset. -/
theorem image_val_filter_attach [DecidableEq α] {U T : Finset α} (hTU : T ⊆ U) :
    (U.attach.filter (fun x : ↥U => (x : α) ∈ T)).image Subtype.val = T := by
  ext z
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hx).2
  · intro hz
    refine Finset.mem_image.mpr ⟨⟨z, hTU hz⟩, ?_, rfl⟩
    simp [hz]

/-- Transport a rainbow count from the colourings of a finite superset to colourings of the
ambient type. -/
theorem image_filter_attach_eq [DecidableEq α] {U T : Finset α} (hTU : T ⊆ U)
    (c : α → Fin 3) (g : ↥U → Fin 3) (hc : ∀ x (hx : x ∈ U), c x = g ⟨x, hx⟩) :
    (U.attach.filter (fun x : ↥U => (x : α) ∈ T)).image g = T.image c := by
  ext z
  constructor
  · intro h
    obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp h
    obtain ⟨-, hxT⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_image.mpr ⟨x, hxT, ?_⟩
    exact (hc x x.2).trans hxz
  · intro h
    obtain ⟨y, hyT, hyz⟩ := Finset.mem_image.mp h
    refine Finset.mem_image.mpr ⟨⟨y, hTU hyT⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨by simp, hyT⟩
    · show g ⟨y, hTU hyT⟩ = z
      rw [← hc y (hTU hyT)]
      exact hyz

/-- First-moment averaging for a family of three-point sets in `α`. -/
theorem key_avg_alpha {ι : Type} [DecidableEq α]
    (I : Finset ι) (F : ι → Finset (Finset α)) (D : ℕ)
    (hcard : ∀ i ∈ I, D ≤ (F i).card)
    (h3 : ∀ i ∈ I, ∀ T ∈ F i, T.card = 3) :
    ∃ c : α → Fin 3, 2 * (I.card * D) ≤
      9 * ∑ i ∈ I, ((F i).filter (fun T => (T.image c).card = 3)).card := by
  classical
  let U : Finset α := I.biUnion (fun i => (F i).biUnion (fun T => T))
  have hmemU : ∀ (i : ι) (hi : i ∈ I) (T : Finset α), T ∈ F i → T ⊆ U := by
    intro i hi T hT x hx
    simp only [U, Finset.mem_biUnion]
    exact ⟨i, hi, T, hT, hx⟩
  let φ : Finset α → Finset ↥U := fun T => U.attach.filter (fun x : ↥U => (x : α) ∈ T)
  let G : ι → Finset (Finset ↥U) := fun i => (F i).image φ
  have hφinj : ∀ (i : ι), i ∈ I → ∀ T ∈ F i, ∀ T' ∈ F i, φ T = φ T' → T = T' := by
    intro i hi T hT T' hT' heq
    have hsubT := hmemU i hi T hT
    have hsubT' := hmemU i hi T' hT'
    refine Finset.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · have hxU : x ∈ U := hsubT hx
      have h1 : (⟨x, hxU⟩ : ↥U) ∈ φ T := by
        refine Finset.mem_filter.mpr ⟨by simp, hx⟩
      rw [heq] at h1
      exact (Finset.mem_filter.mp h1).2
    · have hxU : x ∈ U := hsubT' hx
      have h1 : (⟨x, hxU⟩ : ↥U) ∈ φ T' := by
        refine Finset.mem_filter.mpr ⟨by simp, hx⟩
      rw [← heq] at h1
      exact (Finset.mem_filter.mp h1).2
  have hGcard : ∀ i ∈ I, D ≤ (G i).card := by
    intro i hi
    have hle : (G i).card = (F i).card := by
      refine Finset.card_image_of_injOn ?_
      intro T hT T' hT' heq
      exact hφinj i hi T hT T' hT' heq
    rw [hle]
    exact hcard i hi
  have hG3 : ∀ i ∈ I, ∀ S ∈ G i, S.card = 3 := by
    intro i hi S hS
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    have hsubT := hmemU i hi T hT
    have himg : (φ T).image Subtype.val = T := image_val_filter_attach hsubT
    have hcard : (φ T).card = ((φ T).image Subtype.val).card := by
      refine (Finset.card_image_of_injOn ?_).symm
      intro x _ y _ hxy
      exact Subtype.ext hxy
    rw [hcard, himg]
    exact h3 i hi T hT
  obtain ⟨g, hg⟩ := key_avg I G D hGcard hG3
  -- extend the colouring of `U` to the ambient type
  set f : α → Fin 3 := fun x => if h : x ∈ U then g ⟨x, h⟩ else 0 with hf
  refine ⟨f, ?_⟩
  have hc : ∀ x (hx : x ∈ U), f x = g ⟨x, hx⟩ := by
    intro x hx
    simp only [hf, dif_pos hx]
  have hfilter : ∀ i ∈ I,
      ((F i).filter (fun T => (T.image f).card = 3)).card
        = ((G i).filter (fun S => (S.image g).card = 3)).card := by
    intro i hi
    have hpull : ∀ T ∈ F i, (((φ T).image g).card = 3) ↔ ((T.image f).card = 3) := by
      intro T hT
      rw [image_filter_attach_eq (hmemU i hi T hT) _ g hc]
    rw [show G i = (F i).image φ from rfl, Finset.filter_image]
    have hpred : (F i).filter (fun T => ((φ T).image g).card = 3)
        = (F i).filter (fun T => (T.image f).card = 3) := by
      refine Finset.filter_congr (fun T hT => ?_)
      exact hpull T hT
    rw [hpred]
    refine (Finset.card_image_of_injOn ?_).symm
    intro T hT T' hT' heq
    exact hφinj i hi T (Finset.mem_filter.mp hT).1 T' (Finset.mem_filter.mp hT').1 heq
  have hsum : ∑ i ∈ I, ((G i).filter (fun S => (S.image g).card = 3)).card
      = ∑ i ∈ I, ((F i).filter (fun T => (T.image f).card = 3)).card :=
    Finset.sum_congr rfl (fun i hi => (hfilter i hi).symm)
  rw [hsum] at hg
  exact hg


end OMA.RainbowAveraging

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R2.H1 := by
  intro α ι I F D hcard h3
  classical
  exact OMA.RainbowAveraging.key_avg_alpha I F D hcard h3
