import OMAReductions.R_Erdos627_erdos_627_R1

-- Problem: Erdős Problem 627, step Erdos627.erdos_627.R1.H1 (a step of the merged reduction R1)
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/627.lean:67 (declaration Erdos627.erdos_627)
-- Credit: the reduction `Erdos627.erdos_627.R1` and its hypotheses H1/H2 are @Oceanswave's;
-- this file proves its step H1. Technique credit: Araujo-Filipe-Miyazaki, arXiv:2512.16062.

/-!
# Erdős 627: the real-analytic transfer step `Erdos627.erdos_627.R1.H1`

The merged reduction `Erdos627.erdos_627.R1` (credit: @Oceanswave) splits the open question
"does `f(n) / (n / (log₂ n)^2)` converge?", where `f(n)` is the maximum of `χ(G)/ω(G)` over the
graphs on `n` vertices, into two steps:

* `H2` — a pure-`ℕ`, rational two-sided pinching of `f(n) · (Nat.log 2 n)^2 / n` with slack `1/k`,
  for every `k`;
* `H1` — the real-analytic transfer proved here: such a pinching forces the normalised ratio
  `f(n) / (n / (Real.logb 2 n)^2)` to converge.

This file proves `H1`. It does **not** prove `H2`, and it therefore does not solve Erdős 627.
Araujo–Filipe–Miyazaki (arXiv:2512.16062) prove unconditionally that the `limsup` of
`(log₂ n)^2 f(n)/n` equals `M²`, where `M` is the `limsup` over `s ≤ t` of `log₂ R(s,t)/√(st)`,
and that the `liminf` of `(log₂ n)^2 f(n)/n` is at least `L²`, where `L` is the `liminf` of
`log₂ R(k,k)/k`; they obtain convergence of `f(n)/(n/(log₂ n)²)` only conditionally, assuming
their Conjecture 1.1 together with the existence of the diagonal Ramsey limit
`lim_k log₂ R(k,k)/k`. So `H2` remains the unproved open content: the existence and the value of
the limit are untouched here.

The argument has three parts.

1. *Intervals force convergence* (`tendsto_of_eventually_interval`): if for every `ε > 0` the terms
   `x n` are eventually confined to an interval `[A, A + ε]` (`A = A(ε)`), then any two late terms
   are within `ε` of each other, so `x` is Cauchy, hence convergent in `ℝ`.
2. *`Nat.log` versus `Real.logb`* (`eventually_logb_natLog_ratio`): since
   `2^(Nat.log 2 n) ≤ n < 2^(Nat.log 2 n + 1)`, the two logarithms of `n` differ by less than `1`,
   and `Nat.log 2 n → ∞`; hence `(Real.logb 2 n)^2 / (Nat.log 2 n)^2 → 1`.
3. *Reading the pinching on graphs* (`ratio_le_coloring`, `le_ratio_of_no_small_coloring`, …):
   a proper colouring with `c` colours gives `χ(G) ≤ c`, a clique of size `w` gives `ω(G) ≥ w`,
   the absence of a `(c-1)`-colouring gives `χ(G) ≥ c`, and the absence of a `(w+1)`-clique gives
   `ω(G) ≤ w`; these turn the `ℕ`-inequalities of `H2` into bounds on `⊔ G, χ(G)/ω(G)`.
-/

open Filter
open scoped Topology

namespace Erdos627Transfer

/- ### 1. A real sequence eventually confined to intervals of arbitrarily small length converges -/

/-- If for every `ε > 0` all sufficiently large terms of `x` lie in some interval `[A, A + ε]`,
then `x` converges. -/
theorem tendsto_of_eventually_interval {x : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ A : ℝ, 0 ≤ A ∧ ∃ N : ℕ, ∀ n ≥ N, A ≤ x n ∧ x n ≤ A + ε) :
    ∃ L : ℝ, Tendsto x atTop (𝓝 L) := by
  have hc : CauchySeq x := by
    refine Metric.cauchySeq_iff'.2 ?_
    intro ε hε
    obtain ⟨A, -, N, hN⟩ := h (ε / 2) (by linarith)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have h2 := hN N le_rfl
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (u := x) hc
  exact ⟨L, hL⟩

/- ### 2. `(Real.logb 2 n)^2 / (Nat.log 2 n)^2` tends to `1` -/

/-- `Nat.log 2 n` tends to infinity. -/
theorem tendsto_natLog_atTop : Tendsto (fun n : ℕ => Nat.log 2 n) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ⟨2 ^ b, fun n hn => ?_⟩
  exact Nat.le_log_of_pow_le (by norm_num) hn

/-- For `n ≥ 1`, `Nat.log 2 n` and `Real.logb 2 n` differ by less than `1`. -/
theorem natLog_le_logb {n : ℕ} (hn : 0 < n) :
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) ∧
      Real.logb 2 (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
  have hcast : ((2 : ℝ) ^ Nat.log 2 n) = ((2 ^ Nat.log 2 n : ℕ) : ℝ) := by push_cast; ring
  have h1 : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    rw [hcast]
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.1 hn)
  have h2 : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    have : (n : ℝ) < ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
    simpa [hcast] using this
  constructor
  · have := Real.logb_le_logb_of_le (b := 2) (x := (2 : ℝ) ^ Nat.log 2 n) (y := (n : ℝ))
      (by norm_num) (by positivity : (0:ℝ) < 2 ^ Nat.log 2 n) h1
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  · have := Real.logb_le_logb_of_le (b := 2) (x := (n : ℝ)) (y := (2 : ℝ) ^ (Nat.log 2 n + 1))
      (by norm_num) (by exact_mod_cast hn : (0:ℝ) < n) h2.le
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add, Nat.cast_one] at this
    simpa using this

/-- `(Real.logb 2 n)^2 / (Nat.log 2 n)^2` is eventually within `δ` of `1`. -/
theorem eventually_logb_natLog_ratio :
    ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      1 - δ ≤ (Real.logb 2 (n : ℝ)) ^ 2 / ((Nat.log 2 n : ℝ)) ^ 2 ∧
        (Real.logb 2 (n : ℝ)) ^ 2 / ((Nat.log 2 n : ℝ)) ^ 2 ≤ 1 + δ := by
  intro δ hδ
  have hbig : ∀ᶠ n : ℕ in atTop, max 2 ⌈3 / δ⌉₊ ≤ Nat.log 2 n :=
    tendsto_natLog_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hbig, eventually_ge_atTop 4] with n hn hn4
  have hm2 : 2 ≤ Nat.log 2 n := le_trans (le_max_left _ _) hn
  have hmB : (3 : ℝ) / δ ≤ (Nat.log 2 n : ℝ) := by
    have h2 : ((⌈3 / δ⌉₊ : ℕ) : ℝ) ≤ (Nat.log 2 n : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hn
    calc (3 : ℝ) / δ ≤ (⌈3 / δ⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ _ := h2
  obtain ⟨hlo, hhi⟩ := natLog_le_logb (show 0 < n by omega)
  set m : ℝ := (Nat.log 2 n : ℝ) with hm
  have hm0 : (0 : ℝ) < m := by
    have h : (0 : ℕ) < Nat.log 2 n := by omega
    have h' : (0 : ℝ) < (Nat.log 2 n : ℝ) := by exact_mod_cast h
    simpa [hm] using h'
  have hm1 : 1 ≤ m := by
    have h' : (2 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hm2
    have h2 : (2 : ℝ) ≤ m := by simpa [hm] using h'
    linarith
  have hL0 : 0 ≤ Real.logb 2 (n : ℝ) := le_trans hm0.le hlo
  have h3m : 3 ≤ m * δ := by
    rw [div_le_iff₀ hδ] at hmB
    linarith
  constructor
  · rw [le_div_iff₀ (by positivity : (0 : ℝ) < m ^ 2)]
    nlinarith [hlo, hm1, hL0]
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < m ^ 2)]
    nlinarith [hhi, hL0, hm0, hm1, h3m, hδ]


/- ### 3. Reading colourings, cliques and their obstructions -/

/-- `n ≥ 4` gives `Nat.log 2 n ≥ 2`. -/
theorem two_le_natLog {n : ℕ} (hn : 4 ≤ n) : 2 ≤ Nat.log 2 n := by
  have h : 2 ^ 2 ≤ n := by simpa using hn
  exact Nat.le_log_of_pow_le (by norm_num) h

/-- A proper colouring with `c` colours bounds the chromatic number by `c`. -/
theorem chromaticNumber_toNat_le_of_coloring {n c : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∃ f : Fin n → Fin c, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) :
    G.chromaticNumber.toNat ≤ c := by
  obtain ⟨f, hf⟩ := h
  have hc : G.Colorable c := ⟨SimpleGraph.Coloring.mk f (fun {v w} hvw => hf v w hvw)⟩
  exact ENat.toNat_le_of_le_natCast hc.chromaticNumber_le

/-- A graph on `n ≥ 1` vertices has a clique of size `1`, so its clique number is positive. -/
theorem cliqueNum_pos {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) : 0 < G.cliqueNum := by
  have h : G.IsClique (↑({⟨0, hn⟩} : Finset (Fin n))) := by
    simp
  exact SimpleGraph.IsClique.card_le_cliqueNum (t := ({⟨0, hn⟩} : Finset (Fin n))) (tc := h)

/-- `χ(G)/ω(G) ≤ c/w` when `G` has a proper `c`-colouring and a clique of size `w ≥ 1`. -/
theorem ratio_le_of_coloring {n c w : ℕ} (G : SimpleGraph (Fin n)) (hw : 1 ≤ w)
    (hcol : ∃ f : Fin n → Fin c, ∀ u v : Fin n, G.Adj u v → f u ≠ f v)
    (hcl : ∃ s : Finset (Fin n), s.card = w ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v) :
    (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) ≤ (c : ℝ) / (w : ℝ) := by
  have hχ : (G.chromaticNumber.toNat : ℝ) ≤ (c : ℝ) := by
    have := chromaticNumber_toNat_le_of_coloring hcol
    exact_mod_cast this
  obtain ⟨s, hs, hsc⟩ := hcl
  have hωw : w ≤ G.cliqueNum := by
    have hclique : G.IsClique (s : Set (Fin n)) := hsc
    have := hclique.card_le_cliqueNum
    omega
  have hω : (w : ℝ) ≤ (G.cliqueNum : ℝ) := by exact_mod_cast hωw
  have hw0 : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hω0 : (0 : ℝ) < (G.cliqueNum : ℝ) := lt_of_lt_of_le hw0 hω
  rw [div_le_div_iff₀ hω0 hw0]
  have h1 : (G.chromaticNumber.toNat : ℝ) * (w : ℝ) ≤ (c : ℝ) * (w : ℝ) :=
    mul_le_mul_of_nonneg_right hχ hw0.le
  have h2 : (c : ℝ) * (w : ℝ) ≤ (c : ℝ) * (G.cliqueNum : ℝ) :=
    mul_le_mul_of_nonneg_left hω (by positivity)
  linarith

/-- If no proper colouring with `c - 1` colours exists, then `χ(G) ≥ c`. -/
theorem chromaticNumber_toNat_ge_of_no_coloring {n c : ℕ} {G : SimpleGraph (Fin n)} (hc : 1 ≤ c)
    (h : ∀ f : Fin n → Fin (c - 1), ∃ u v : Fin n, G.Adj u v ∧ f u = f v) :
    c ≤ G.chromaticNumber.toNat := by
  by_contra! hlt
  have hle : G.chromaticNumber.toNat ≤ c - 1 := by omega
  obtain ⟨φ⟩ := G.colorable_chromaticNumber_of_fintype
  obtain ⟨u, v, hadj, heq⟩ := h fun x => Fin.castLE hle (φ x)
  exact φ.valid hadj (Fin.castLE_injective hle heq)

/-- If there is no clique of size `w + 1`, then `ω(G) ≤ w`. -/
theorem cliqueNum_le_of_no_clique {n w : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ s : Finset (Fin n), s.card = w + 1 → ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ ¬ G.Adj u v) :
    G.cliqueNum ≤ w := by
  by_contra! hlt
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hcard : w + 1 ≤ s.card := by
    rw [hs.2]
    omega
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨u, hu, v, hv, huv, hnv⟩ := h t htc
  exact hnv (hs.1 (ht hu) (ht hv) huv)

/-- `c/w ≤ χ(G)/ω(G)` when `G` has no `(c-1)`-colouring and no clique of size `w+1`. -/
theorem le_ratio_of_no_coloring {n c w : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (hc : 1 ≤ c) (hw : 1 ≤ w)
    (hnocol : ∀ f : Fin n → Fin (c - 1), ∃ u v : Fin n, G.Adj u v ∧ f u = f v)
    (hnocl : ∀ s : Finset (Fin n), s.card = w + 1 → ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ ¬ G.Adj u v) :
    (c : ℝ) / (w : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) := by
  have hχ : (c : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by
    have := chromaticNumber_toNat_ge_of_no_coloring hc hnocol
    exact_mod_cast this
  have hω : (G.cliqueNum : ℝ) ≤ (w : ℝ) := by
    have := cliqueNum_le_of_no_clique hnocl
    exact_mod_cast this
  have hw0 : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hωpos : 0 < G.cliqueNum := cliqueNum_pos hn G
  have hω0 : (0 : ℝ) < (G.cliqueNum : ℝ) := by exact_mod_cast hωpos
  rw [div_le_div_iff₀ hw0 hω0]
  have h1 : (c : ℝ) * (G.cliqueNum : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * (G.cliqueNum : ℝ) :=
    mul_le_mul_of_nonneg_right hχ hω0.le
  have h2 : (G.chromaticNumber.toNat : ℝ) * (G.cliqueNum : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * (w : ℝ) :=
    mul_le_mul_of_nonneg_left hω (by positivity)
  linarith

end Erdos627Transfer

open Erdos627Transfer in
/-- **The transfer step `Erdos627.erdos_627.R1.H1`.**

If `f(n) · (Nat.log 2 n)^2 / n` can be pinched between `p/q` and `p/q + 1/k` for every `k` and
all large `n` (hypothesis `H2` of the merged reduction, credited to @Oceanswave), then the
normalised ratio `f(n) / (n / (Real.logb 2 n)^2)` converges.  The open content of Erdős 627 —
whether that pinching holds, and hence whether the limit exists — is *not* touched here; the only
known route to convergence is conditional on Conjecture 1.1 of arXiv:2512.16062 together with the
existence of the diagonal Ramsey limit `lim_k log₂ R(k,k)/k`. -/
theorem OMA.solution : OMA.R_Erdos627_erdos_627_R1.H1 := by
  unfold OMA.R_Erdos627_erdos_627_R1.H1
  intro hpinch
  refine tendsto_of_eventually_interval (x := fun n : ℕ =>
    Erdos627.maxChromaticCliqueRatio n / ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2)) ?_
  intro ε hε
  -- pick `k` with `1/k ≤ ε/4`
  have hε4 : (0 : ℝ) < 4 / ε := by positivity
  obtain ⟨k, hk1, hkε⟩ : ∃ k : ℕ, 1 ≤ k ∧ (1 : ℝ) / (k : ℝ) ≤ ε / 4 := by
    refine ⟨max 1 ⌈4 / ε⌉₊, le_max_left _ _, ?_⟩
    have hkge : 4 / ε ≤ ((max 1 ⌈4 / ε⌉₊ : ℕ) : ℝ) := by
      have h1 : (4 : ℝ) / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈4 / ε⌉₊ : ℕ) : ℝ) ≤ ((max 1 ⌈4 / ε⌉₊ : ℕ) : ℝ) := by
        exact_mod_cast le_max_right 1 ⌈4 / ε⌉₊
      linarith
    have hkpos : (0 : ℝ) < ((max 1 ⌈4 / ε⌉₊ : ℕ) : ℝ) := by
      have : 0 < max 1 ⌈4 / ε⌉₊ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      exact_mod_cast this
    have := one_div_le_one_div_of_le hε4 hkge
    rwa [one_div_div] at this
  obtain ⟨p, q, N₀, hq, hN₀, hmain⟩ := hpinch k hk1
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  set A : ℝ := (p : ℝ) / (q : ℝ) with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  set δ : ℝ := min (ε / (8 * (A + 1))) (1 / 2) with hδ
  have hA1 : (0 : ℝ) < A + 1 := by linarith
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 := by
    have h := min_le_right (ε / (8 * (A + 1))) (1 / 2 : ℝ)
    rw [hδ]; linarith
  have hδhalf : δ ≤ 1 / 2 := by
    have h := min_le_right (ε / (8 * (A + 1))) (1 / 2 : ℝ)
    rw [hδ]; linarith
  have hδA : δ * (A + 1) ≤ ε / 8 := by
    have hle : δ ≤ ε / (8 * (A + 1)) := by
      rw [hδ]; exact min_le_left _ _
    calc δ * (A + 1) ≤ (ε / (8 * (A + 1))) * (A + 1) :=
          mul_le_mul_of_nonneg_right hle (by linarith)
      _ = ε / 8 := by field_simp
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (eventually_logb_natLog_ratio δ hδ0)
  refine ⟨A * (1 - δ), ?_, max (max N₀ N₁) 4, ?_⟩
  · exact mul_nonneg hA0 (by linarith)
  intro n hn
  have hnN₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm2 : 2 ≤ Nat.log 2 n := two_le_natLog hn4
  set L2 : ℝ := ((Nat.log 2 n : ℝ)) ^ 2 with hL2
  have hm0 : (0 : ℝ) < (Nat.log 2 n : ℝ) := by
    have h : (0 : ℕ) < Nat.log 2 n := by omega
    exact_mod_cast h
  have hL2pos : 0 < L2 := by rw [hL2]; positivity
  obtain ⟨hupper, hlower⟩ := hmain n hnN₀
  -- the upper bound on `f n` coming from the pinching hypothesis
  have hfupper : Erdos627.maxChromaticCliqueRatio n ≤ (A + 1 / (k : ℝ)) * ((n : ℝ) / L2) := by
    have hstep : ∀ G : SimpleGraph (Fin n),
        (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) ≤ (A + 1 / (k : ℝ)) * ((n : ℝ) / L2) := by
      intro G
      obtain ⟨c, w, hw1, hcol, hcl, hineq⟩ := hupper G
      have h1 : (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) ≤ (c : ℝ) / (w : ℝ) :=
        ratio_le_of_coloring G hw1 hcol hcl
      have hw0 : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
      have hcast : (c : ℝ) * ((k : ℝ) * (q : ℝ) * L2) ≤
          ((k : ℝ) * (p : ℝ) + (q : ℝ)) * (n : ℝ) * (w : ℝ) := by
        have h' : ((k * q * c * (Nat.log 2 n) ^ 2 : ℕ) : ℝ) ≤ (((k * p + q) * w * n : ℕ) : ℝ) := by
          exact_mod_cast hineq
        push_cast at h'
        rw [hL2]
        nlinarith [h']
      have hcw : (c : ℝ) / (w : ℝ) ≤
          ((k : ℝ) * (p : ℝ) + (q : ℝ)) * (n : ℝ) / ((k : ℝ) * (q : ℝ) * L2) := by
        rw [div_le_div_iff₀ hw0 (by positivity)]
        linarith [hcast]
      have hEq : ((k : ℝ) * (p : ℝ) + (q : ℝ)) * (n : ℝ) / ((k : ℝ) * (q : ℝ) * L2)
          = (A + 1 / (k : ℝ)) * ((n : ℝ) / L2) := by
        rw [hA]
        field_simp
      rw [hEq] at hcw
      linarith [h1, hcw]
    calc Erdos627.maxChromaticCliqueRatio n
        = ⨆ G : SimpleGraph (Fin n), (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) := rfl
      _ ≤ _ := ciSup_le hstep
  -- the lower bound on `f n`
  have hflower : A * ((n : ℝ) / L2) ≤ Erdos627.maxChromaticCliqueRatio n := by
    obtain ⟨G, c, w, hc1, hw1, hnocol, hnocl, hineq2⟩ := hlower
    have hG : (c : ℝ) / (w : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) :=
      le_ratio_of_no_coloring G (by omega) hc1 hw1 hnocol hnocl
    have hbdd : BddAbove (Set.range fun G : SimpleGraph (Fin n) =>
        (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ)) := by
      refine ⟨(n : ℝ), ?_⟩
      rintro _ ⟨H, rfl⟩
      have hχn : (H.chromaticNumber.toNat : ℝ) ≤ (n : ℝ) := by
        have h1 : H.chromaticNumber ≤ (n : ℕ∞) := by
          simpa using SimpleGraph.chromaticNumber_le_card (G := H)
        have h2 := ENat.toNat_le_of_le_natCast h1
        exact_mod_cast h2
      rcases Nat.eq_zero_or_pos H.cliqueNum with h0 | hpos
      · simp [h0]
      · have hposR : (0 : ℝ) < (H.cliqueNum : ℝ) := by exact_mod_cast hpos
        rw [div_le_iff₀ hposR]
        have h1 : (1 : ℝ) ≤ (H.cliqueNum : ℝ) := by exact_mod_cast hpos
        nlinarith [hχn, h1, hnpos]
    have hsup : (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ) ≤
        Erdos627.maxChromaticCliqueRatio n := le_ciSup hbdd G
    have hcw : A * ((n : ℝ) / L2) ≤ (c : ℝ) / (w : ℝ) := by
      have hw0 : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
      have hcast : (p : ℝ) * (w : ℝ) * (n : ℝ) ≤ (q : ℝ) * (c : ℝ) * L2 := by
        have h' : ((p * w * n : ℕ) : ℝ) ≤ ((q * c * (Nat.log 2 n) ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hineq2
        push_cast at h'
        rw [hL2]
        nlinarith [h']
      have hkey : (p : ℝ) * (n : ℝ) / ((q : ℝ) * L2) ≤ (c : ℝ) / (w : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hw0]
        linarith [hcast]
      have hEq : A * ((n : ℝ) / L2) = (p : ℝ) * (n : ℝ) / ((q : ℝ) * L2) := by
        rw [hA]
        field_simp
      rw [hEq]
      exact hkey
    linarith [hG, hsup, hcw]
  -- transfer both bounds to `f n * L2 / n`
  have hxlow : A ≤ Erdos627.maxChromaticCliqueRatio n * L2 / (n : ℝ) := by
    rw [le_div_iff₀ hnpos]
    have h := mul_le_mul_of_nonneg_right hflower hL2pos.le
    have hEq : A * ((n : ℝ) / L2) * L2 = A * (n : ℝ) := by
      field_simp
    rwa [hEq] at h
  have hxup : Erdos627.maxChromaticCliqueRatio n * L2 / (n : ℝ) ≤ A + 1 / (k : ℝ) := by
    rw [div_le_iff₀ hnpos]
    have h := mul_le_mul_of_nonneg_right hfupper hL2pos.le
    have hEq : (A + 1 / (k : ℝ)) * ((n : ℝ) / L2) * L2 = (A + 1 / (k : ℝ)) * (n : ℝ) := by
      field_simp
    rwa [hEq] at h
  have hx0 : 0 ≤ Erdos627.maxChromaticCliqueRatio n * L2 / (n : ℝ) := le_trans hA0 hxlow
  have hrlo : 1 - δ ≤ (Real.logb 2 (n : ℝ)) ^ 2 / L2 := by
    rw [hL2]
    exact (hN₁ n hnN₁).1
  have hrhi : (Real.logb 2 (n : ℝ)) ^ 2 / L2 ≤ 1 + δ := by
    rw [hL2]
    exact (hN₁ n hnN₁).2
  have hrpos : 0 ≤ (Real.logb 2 (n : ℝ)) ^ 2 / L2 := by linarith
  have hxid : Erdos627.maxChromaticCliqueRatio n / ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2)
      = Erdos627.maxChromaticCliqueRatio n * (Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) := by
    field_simp
  have hy : Erdos627.maxChromaticCliqueRatio n * (Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ)
      = (Erdos627.maxChromaticCliqueRatio n * L2 / (n : ℝ)) *
        ((Real.logb 2 (n : ℝ)) ^ 2 / L2) := by
    rw [hL2]
    field_simp
  rw [hxid, hy]
  constructor
  · have h := mul_le_mul hxlow hrlo (by linarith) hx0
    linarith [h]
  · have h1 : (Erdos627.maxChromaticCliqueRatio n * L2 / (n : ℝ)) *
        ((Real.logb 2 (n : ℝ)) ^ 2 / L2) ≤ (A + 1 / (k : ℝ)) * (1 + δ) :=
      mul_le_mul hxup hrhi hrpos (by positivity)
    have h2 : (A + 1 / (k : ℝ)) * (1 + δ) ≤ A * (1 - δ) + ε := by
      have hstep : (1 / (k : ℝ)) * (1 + δ) ≤ 3 * ε / 8 := by
        have h16 : (1 + δ) ≤ 3 / 2 := by linarith [hδhalf]
        calc (1 / (k : ℝ)) * (1 + δ) ≤ (ε / 4) * (3 / 2) :=
              mul_le_mul hkε h16 (by linarith) (by linarith)
          _ = 3 * ε / 8 := by ring
      have hAδ : A * δ ≤ ε / 8 := by linarith [hδA]
      nlinarith [hstep, hAδ, hε, hA0, hδ0]
    linarith [h1, h2]

