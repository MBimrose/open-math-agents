import OMAReductions.R_OpenQuantumProblem35_ame_11_3_open_R1
-- Step OpenQuantumProblem35.ame_11_3_open.R1.H2: hypothesis H2 of reduction OpenQuantumProblem35.ame_11_3_open.R1
-- Proof written for this step from A. J. Scott, PRA 69, 052330 (2004), average-purity bound;
-- the merged reduction R_OpenQuantumProblem35_ame_11_3_open_R1 is used as ambient context.
--
-- Scott's average-purity criterion (A. J. Scott, "Multipartite entanglement,
-- quantum-error-correcting codes, and entangling power of quantum evolutions",
-- Phys. Rev. A 69, 052330 (2004), Sec. II), proved from scratch; no spectral theory,
-- no positivity of the reduced state, only the Frobenius expansion
--   ||rho - c*1||_F^2 = purity - 2 c (Re tr rho) + c^2 dim
-- together with tr rho = ||psi||^2 = 1 (the partial trace summed over the bijection
-- Config m d x Config (n-m) d = Config n d).

open scoped BigOperators
open OpenQuantumProblem35

/-!
Scott's average-purity bound (A. J. Scott, PRA 69, 052330 (2004)): the general lemma behind
`OpenQuantumProblem35.ame_11_3_open.R1.H2`.

For a normalised `n`-qudit state `ψ` and any `m ≤ n`, the purity of the `m`-party reduction is

  `purity = (d^m)⁻¹ + ∑_{x,y} ‖ρ_{xy} - δ_{xy} / (d^m)‖²`,

so `purity ≥ (d^m)⁻¹`, with equality exactly when `ρ` is maximally mixed.  The proof is
elementary: expanding the Frobenius distance from `c • 1` gives
`‖ρ - c • 1‖² = purity - 2 c (Re tr ρ) + c² (d^m)`, and `tr ρ = ‖ψ‖² = 1`.

Verified upstream lemmas used: `reducedDensityFirst` is the partial trace over the last `n - m`
parties, `maximallyMixed m d = (d^m)⁻¹ • 1`, and `card_config`.
-/

namespace OMAStep

variable {n d m : ℕ}

/-- Every index of `Fin n` is a left index or a right index when `m ≤ n`. -/
lemma eq_left_or_right (hm : m ≤ n) (t : Fin n) :
    (∃ i : Fin m, t = leftIndex hm i) ∨ (∃ j : Fin (n - m), t = rightIndex hm j) := by
  by_cases h : t.1 < m
  · exact Or.inl ⟨⟨t.1, h⟩, by ext; simp [leftIndex]⟩
  · refine Or.inr ⟨⟨t.1 - m, by omega⟩, ?_⟩
    ext
    simp [rightIndex]
    omega

/-- Splitting a configuration into its first `m` and last `n - m` entries is a bijection. -/
def splitEquiv (hm : m ≤ n) : Config m d × Config (n - m) d ≃ Config n d where
  toFun p := combineFirst m hm p.1 p.2
  invFun c := (fun i => c (leftIndex hm i), fun j => c (rightIndex hm j))
  left_inv := by
    rintro ⟨x, z⟩
    simp only [combineFirst_leftIndex, combineFirst_rightIndex]
  right_inv := by
    intro c
    funext t
    rcases eq_left_or_right hm t with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · simp
    · have hnot : ¬ m + j.1 < m := by omega
      simp [combineFirst, rightIndex, hnot]

/-- The trace of a reduction is the squared norm of the state. -/
lemma trace_reduction (hm : m ≤ n) {ψ : StateVector n d} (hψ : IsNormalized ψ) :
    ∑ x : Config m d, reducedDensityFirst (n := n) (d := d) m hm ψ x x = 1 := by
  have hnorm : ‖ψ‖ = 1 := hψ
  have hstar : ∀ a : ℂ, a * star a = ((‖a‖ : ℂ)) ^ 2 := by
    intro a
    rw [RCLike.star_def]
    exact RCLike.mul_conj a
  have hbij : ∑ x : Config m d, ∑ z : Config (n - m) d,
      ((‖ψ (combineFirst m hm x z)‖ : ℂ)) ^ 2 = ∑ c : Config n d, ((‖ψ c‖ : ℂ)) ^ 2 := by
    rw [← Equiv.sum_comp (splitEquiv (d := d) hm) (fun c : Config n d => ((‖ψ c‖ : ℂ)) ^ 2)]
    simp only [splitEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  calc ∑ x : Config m d, reducedDensityFirst (n := n) (d := d) m hm ψ x x
      = ∑ x : Config m d, ∑ z : Config (n - m) d,
          ((‖ψ (combineFirst m hm x z)‖ : ℂ)) ^ 2 := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        show (∑ z : Config (n - m) d,
            ψ (combineFirst m hm x z) * star (ψ (combineFirst m hm x z)))
          = ∑ z : Config (n - m) d, ((‖ψ (combineFirst m hm x z)‖ : ℂ)) ^ 2
        exact Finset.sum_congr rfl (fun z _ => hstar _)
    _ = ∑ c : Config n d, ((‖ψ c‖ : ℂ)) ^ 2 := hbij
    _ = ((∑ c : Config n d, ‖ψ c‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    _ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by rw [EuclideanSpace.norm_sq_eq]
    _ = 1 := by rw [hnorm]; norm_num

/-- The real part of the trace of a reduction is `1`. -/
lemma trace_re_reduction (hm : m ≤ n) {ψ : StateVector n d} (hψ : IsNormalized ψ) :
    ∑ x : Config m d, (reducedDensityFirst (n := n) (d := d) m hm ψ x x).re = 1 := by
  have h := trace_reduction (d := d) hm hψ
  have h2 : (∑ x : Config m d, reducedDensityFirst (n := n) (d := d) m hm ψ x x).re
      = (1 : ℂ).re := by rw [h]
  rwa [Complex.re_sum, Complex.one_re] at h2

/-- Removing a real scalar from a complex number. -/
lemma norm_sq_sub_real (z : ℂ) (c : ℝ) :
    ‖z - (c : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - 2 * c * z.re + c ^ 2 := by
  rw [Complex.sq_norm (z - (c : ℂ)), Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm z, Complex.normSq_apply]
  ring

/-- Termwise splitting of the Frobenius distance from the matrix `w • 1`. -/
lemma sum_norm_sq_ite (ρ : Config m d → Config m d → ℂ) (x : Config m d) (w : ℂ) :
    ∑ y : Config m d, ‖ρ x y - (if x = y then w else 0)‖ ^ 2
      = (∑ y : Config m d, ‖ρ x y‖ ^ 2) + (‖ρ x x - w‖ ^ 2 - ‖ρ x x‖ ^ 2) := by
  have hterm : ∀ y : Config m d,
      ‖ρ x y - (if x = y then w else 0)‖ ^ 2
        = ‖ρ x y‖ ^ 2 + (if y = x then ‖ρ x x - w‖ ^ 2 - ‖ρ x x‖ ^ 2 else 0) := by
    intro y
    by_cases hy : y = x
    · subst hy; simp
    · rw [if_neg hy, if_neg (Ne.symm hy), add_zero]
      simp
  calc ∑ y : Config m d, ‖ρ x y - (if x = y then w else 0)‖ ^ 2
      = ∑ y : Config m d,
          (‖ρ x y‖ ^ 2 + (if y = x then ‖ρ x x - w‖ ^ 2 - ‖ρ x x‖ ^ 2 else 0)) :=
        Finset.sum_congr rfl (fun y _ => hterm y)
    _ = (∑ y : Config m d, ‖ρ x y‖ ^ 2)
          + ∑ y : Config m d, (if y = x then ‖ρ x x - w‖ ^ 2 - ‖ρ x x‖ ^ 2 else 0) :=
        Finset.sum_add_distrib
    _ = (∑ y : Config m d, ‖ρ x y‖ ^ 2) + (‖ρ x x - w‖ ^ 2 - ‖ρ x x‖ ^ 2) := by
        rw [Finset.sum_ite_eq']
        simp

/-- Scott's purity decomposition: `purity = c + ‖ρ - c • 1‖_F²` for any `c` with `c * d^m = 1`. -/
theorem purity_decomposition (hm : m ≤ n) {ψ : StateVector n d} (hψ : IsNormalized ψ)
    (c : ℝ) (hc : c * (((d ^ m : ℕ)) : ℝ) = 1) :
    ∑ x : Config m d, ∑ y : Config m d,
        ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y‖ ^ 2
      = c
        + ∑ x : Config m d, ∑ y : Config m d,
            ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y - (if x = y then (c : ℂ) else 0)‖ ^ 2 := by
  classical
  set ρ : Config m d → Config m d → ℂ := reducedDensityFirst (n := n) (d := d) m hm ψ with hρ
  have hcast : (((d ^ m : ℕ)) : ℝ) = (d : ℝ) ^ m := by push_cast; ring
  have hcdm : c * (d : ℝ) ^ m = 1 := by rw [← hcast]; exact hc
  have hcard : ((Fintype.card (Config m d) : ℝ)) = (((d ^ m : ℕ)) : ℝ) := by
    rw [card_config]
  have hdiff : ∑ x : Config m d, (‖ρ x x - (c : ℂ)‖ ^ 2 - ‖ρ x x‖ ^ 2) = -c := by
    have hstep : ∑ x : Config m d, (‖ρ x x - (c : ℂ)‖ ^ 2 - ‖ρ x x‖ ^ 2)
        = ∑ x : Config m d, (-2 * c * (ρ x x).re + c ^ 2) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [norm_sq_sub_real]
      ring
    rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
    have htre : ∑ x : Config m d, (ρ x x).re = 1 := by
      rw [hρ]
      exact trace_re_reduction (d := d) hm hψ
    rw [htre, mul_one]
    have hcdm2 : (((d ^ m : ℕ)) : ℝ) * c ^ 2 = c := by
      calc (((d ^ m : ℕ)) : ℝ) * c ^ 2 = (c * (d : ℝ) ^ m) * c := by
            rw [hcast]; ring
        _ = 1 * c := by rw [hcdm]
        _ = c := one_mul c
    rw [hcdm2]
    ring
  have hsplit : ∑ x : Config m d, ∑ y : Config m d,
        ‖ρ x y - (if x = y then (c : ℂ) else 0)‖ ^ 2
      = (∑ x : Config m d, ∑ y : Config m d, ‖ρ x y‖ ^ 2)
        + ∑ x : Config m d, (‖ρ x x - (c : ℂ)‖ ^ 2 - ‖ρ x x‖ ^ 2) := by
    have h1 : ∑ x : Config m d, ∑ y : Config m d,
          ‖ρ x y - (if x = y then (c : ℂ) else 0)‖ ^ 2
        = ∑ x : Config m d,
            ((∑ y : Config m d, ‖ρ x y‖ ^ 2) + (‖ρ x x - (c : ℂ)‖ ^ 2 - ‖ρ x x‖ ^ 2)) :=
      Finset.sum_congr rfl (fun x _ => sum_norm_sq_ite ρ x (c : ℂ))
    rw [h1, Finset.sum_add_distrib]
  rw [hsplit, hdiff]
  ring

end OMAStep

/-- Scott's purity lemma at the exact form of `OpenQuantumProblem35.ame_11_3_open.R1.H2`. -/
theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_11_3_open_R1.H2 := by
  intro n d m hd hm ψ hψ
  classical
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hpos : (0 : ℝ) < (d : ℝ) ^ m := pow_pos hdpos m
  set c : ℝ := ((d : ℝ) ^ m)⁻¹ with hc
  have hcast : (((d ^ m : ℕ)) : ℝ) = (d : ℝ) ^ m := by push_cast; ring
  have hcdm : c * (((d ^ m : ℕ)) : ℝ) = 1 := by
    rw [hc, hcast]
    exact inv_mul_cancel₀ (ne_of_gt hpos)
  have hpure := OMAStep.purity_decomposition (n := n) (d := d) (m := m) hm hψ c hcdm
  have hnonneg : (0 : ℝ) ≤ ∑ x : Config m d, ∑ y : Config m d,
      ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y - (if x = y then (c : ℂ) else 0)‖ ^ 2 :=
    Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => by positivity))
  constructor
  · linarith [hpure, hnonneg]
  · intro hle
    have hzero : (∑ x : Config m d, ∑ y : Config m d,
        ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y - (if x = y then (c : ℂ) else 0)‖ ^ 2)
        = 0 := by
      linarith [hpure, hle]
    have hterm : ∀ x y, reducedDensityFirst (n := n) (d := d) m hm ψ x y
        = (if x = y then (c : ℂ) else 0) := by
      intro x y
      have h2 : ∀ x ∈ (Finset.univ : Finset (Config m d)),
          (∑ y : Config m d, ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y
            - (if x = y then (c : ℂ) else 0)‖ ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (s := (Finset.univ : Finset (Config m d)))
          (fun x _ => Finset.sum_nonneg (fun y _ => by positivity))).1 hzero
      have h3 := h2 x (Finset.mem_univ x)
      have h4 : ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y
          - (if x = y then (c : ℂ) else 0)‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (s := (Finset.univ : Finset (Config m d)))
          (fun y _ => by positivity)).1 h3 y (Finset.mem_univ y)
      have h5 : ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y
          - (if x = y then (c : ℂ) else 0)‖ = 0 := by
        nlinarith [norm_nonneg (reducedDensityFirst (n := n) (d := d) m hm ψ x y
          - (if x = y then (c : ℂ) else 0)), h4]
      exact sub_eq_zero.1 (norm_eq_zero.1 h5)
    have hcreal : (((Fintype.card (Config m d) : ℝ))⁻¹) = c := by
      rw [card_config, hcast, hc]
    have hcc : (c : ℂ) = ((Fintype.card (Config m d) : ℂ))⁻¹ := by
      have h2 : ((Fintype.card (Config m d) : ℂ)) = (((Fintype.card (Config m d) : ℝ)) : ℂ) := by
        push_cast; ring
      rw [h2, ← Complex.ofReal_inv, hcreal]
    show reducedDensityFirst (n := n) (d := d) m hm ψ = maximallyMixed m d
    funext x y
    rw [maximallyMixed_apply, hterm x y]
    by_cases hxy : x = y
    · subst hxy
      simpa using hcc
    · simp [hxy]
