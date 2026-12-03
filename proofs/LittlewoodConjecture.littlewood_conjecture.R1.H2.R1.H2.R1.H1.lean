import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R1

-- Step LittlewoodConjecture.littlewood_conjecture.R1.H2.R1.H2.R1.H1
-- From the explicit integer-threshold form of the irrational case, derive the `liminf` form.
-- Content: turn the eventually-`ε` lower bounds `ε ≤ n * ‖nα‖` into integer thresholds
-- (`m = ⌈ε⁻¹⌉ + 1`, `N` from `eventually_atTop`), feed them to the threshold hypothesis, get for
-- every `k ≥ 1` arbitrarily large `n` with `k * f n < 1`, hence `liminf f ≤ 1/k` for all `k`,
-- hence `liminf f ≤ 0`; with `f ≥ 0` pointwise this gives `liminf f = 0`.

namespace OMA.LittlewoodThresholdStep

open Filter

/-- A positive `ε` lower bound converts into an integer threshold. -/
lemma exists_threshold {g : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ n : ℕ in atTop, ε ≤ g n) :
    ∃ m N : ℕ, 1 ≤ m ∧ ∀ n : ℕ, N ≤ n → 1 ≤ (m : ℝ) * g n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  have hth : ε⁻¹ ≤ ((⌈ε⁻¹⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hm : ε⁻¹ ≤ ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℝ) := by
    have hle : ((⌈ε⁻¹⌉₊ : ℕ) : ℝ) ≤ ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have hone : (1 : ℝ) ≤ ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℝ) * ε := by
    have h := mul_le_mul_of_nonneg_right hm (le_of_lt hε)
    rwa [inv_mul_cancel₀ (ne_of_gt hε)] at h
  refine ⟨⌈ε⁻¹⌉₊ + 1, N, by omega, fun n hn => ?_⟩
  calc (1 : ℝ) ≤ ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℝ) * ε := hone
    _ ≤ ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℝ) * g n :=
        mul_le_mul_of_nonneg_left (hN n hn) (by positivity)

end OMA.LittlewoodThresholdStep

open Filter OMA.LittlewoodThresholdStep in
theorem OMA.solution :
    OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro hth α β hα hβ hεα hεβ
  obtain ⟨ε₁, hε₁pos, hε₁⟩ := hεα
  obtain ⟨ε₂, hε₂pos, hε₂⟩ := hεβ
  obtain ⟨m₁, N₁, hm₁, hb₁⟩ := exists_threshold hε₁pos hε₁
  obtain ⟨m₂, N₂, hm₂, hb₂⟩ := exists_threshold hε₂pos hε₂
  have hkey := hth α β hα hβ ⟨m₁, N₁, hm₁, hb₁⟩ ⟨m₂, N₂, hm₂, hb₂⟩
  have hnonneg : ∀ n : ℕ,
      (0 : ℝ) ≤ (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β) := by
    intro n
    have h1 := distToNearestInt_nonneg ((n : ℕ) * α)
    have h2 := distToNearestInt_nonneg ((n : ℕ) * β)
    have h0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    exact mul_nonneg (mul_nonneg h0 h1) h2
  have hfreqk : ∀ k : ℕ, 1 ≤ k → ∃ᶠ n : ℕ in atTop,
      (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β) ≤ 1 / (k : ℝ) := by
    intro k hk
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hnk⟩ := hkey k N hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    refine ⟨n, hn, ?_⟩
    refine (le_div_iff₀ hkpos).mpr ?_
    have hnk' : ((k : ℝ)) *
        ((n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) < 1 := by
      simpa using hnk
    linarith
  refine le_antisymm ?_ ?_
  · -- `liminf ≤ 0`: for every `δ > 0` we have `liminf ≤ 1/(k+1) ≤ δ`
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨k, hkδ⟩ := exists_nat_one_div_lt hδ
    have hle : atTop.liminf (fun n : ℕ =>
        (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) ≤ 1 / ((k : ℝ) + 1) := by
      refine Filter.liminf_le_of_frequently_le (f := atTop) (u := fun n : ℕ =>
        (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β))
        (a := 1 / ((k : ℝ) + 1)) ?_ ?_
      · simpa using hfreqk (k + 1) (by omega)
      · refine ⟨0, ?_⟩
        rw [Filter.eventually_map]
        exact Filter.Eventually.of_forall hnonneg
    have hkδ' : 1 / ((k : ℝ) + 1) ≤ δ := le_of_lt hkδ
    linarith
  · -- `0 ≤ liminf`: every term is a product of nonnegative factors, and `liminf` is bounded below
    refine Filter.le_liminf_of_le (f := atTop) (u := fun n : ℕ =>
      (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) (a := 0) ?_ ?_
    · -- the image is frequently small, so it does not tend to `+∞`
      refine ⟨0, fun a ha => ?_⟩
      rw [Filter.eventually_map] at ha
      by_contra hlt
      push_neg at hlt
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hlt
      have hfreq' : ∃ᶠ n : ℕ in atTop,
          (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β) ≤ 1 / ((j : ℝ) + 1) := by
        have := hfreqk (j + 1) (by omega)
        simpa using this
      obtain ⟨n, hn1, hn2⟩ := (hfreq'.and_eventually ha).exists
      have : 1 / ((j : ℝ) + 1) < a := hj
      linarith
    · filter_upwards with n
      exact hnonneg n
