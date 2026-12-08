import OMAReductions.R_Erdos873_erdos_873_R2

/-!
# R2.H1 — the packing bridge: uniform relative divisor clustering ⇒ dyadic window counts

**Credit.** The mathematical idea of the proof — the clustered-divisor span bounds, the same-residue
starts, the geometric/dyadic counting and the exponent comparison — is due to **@jgabel27's
2026-11-30 desk note** (also the source of the `h,s,M` transformation used in the parent reduction).
The Lean development below is carried out here: the span lemma, the residue-class and geometric
cardinality estimates, and the logarithmic/asymptotic comparisons are all stated and proved in this
file, so the step is a self-contained kernel-checked proof of the implication.

This file proves step `Erdos873.erdos_873.R2.H1`, i.e. the implication
"uniform relative divisor clustering ⇒ the eventual dyadic lcm-window count bounds" (`H1` of the
reduction `Erdos873.erdos_873.R2`), where

`ClusterHyp d C` : every `L` has at most `C` divisors in any `[u, u+u/R]` with `0 < u ≤ L`, `R^d ≥ L`, `R ≥ 2`
(`d = 1/ρ`; this is the form a #886-type divisor-clustering bound supplies), and

`BridgeHyp` : ∀ a d, 0 < a 0 → StrictMono a → 1 ≤ d → ∃ k, ∀ᶠ m, #{i < 2^m | lcm_{j<k} a(i+j) < 2^m} < (2^m)^{1/d}.

Argument: fix `d`, let `e = 2d` and `C` from the clustering hypothesis at `e`; take `k = C+1` and,
for `X = 2^m`, `R = 2^r` with `r = ⌈m/(2d)⌉` (so `R^{2d} ≥ 2^m > L` for every window lcm `L < 2^m`).
A good window (`lcm < 2^m`) with `u = a i` cannot have `a(i+k-1) ≤ u + u/R`, else its `k` terms are
distinct divisors of `L` in `[u, u+u/R]`. Hence consecutive good starts in the same residue class
mod `k` satisfy `a i' ≥ a i (1 + 1/R)`. Summing over the `k` residue classes and bounding each class
by the geometric-cardinality lemma gives `F ≤ k·(1 + log(2^m)/log(1+1/R)) ≤ 4 k m R`, and
`4 k m 2^{m/(2d)+1} < 2^{m/d}` for `m` large.
-/

namespace E873H1

open Filter
open scoped Classical

/- ## 1. The span lemma: a short window makes its terms clustered divisors of its lcm -/

theorem span_of_cluster {a : ℕ → ℕ} {e C : ℕ}
    (hC : ∀ (L u R : ℕ), 0 < u → u ≤ L → L ≤ R ^ e → 2 ≤ R →
      (L.divisors.filter (fun d => u ≤ d ∧ d ≤ u + u / R)).card ≤ C)
    (hpos : 0 < a 0) (hmono : StrictMono a) {k i R : ℕ} (hR : 2 ≤ R) (hk : C < k)
    (hLR : (Finset.range k).lcm (fun m => a (i + m)) ≤ R ^ e) :
    a i + a i / R < a (i + k - 1) := by
  have hk1 : 1 ≤ k := by omega
  have hai_pos : 0 < a i := lt_of_lt_of_le hpos (hmono.monotone (Nat.zero_le i))
  have hterm_ne : ∀ j ∈ Finset.range k, a (i + j) ≠ 0 := by
    intro j _
    exact ne_of_gt (lt_of_lt_of_le hpos (hmono.monotone (Nat.zero_le (i + j))))
  set L := (Finset.range k).lcm (fun m => a (i + m)) with hL
  have hLne : L ≠ 0 := by
    rw [hL]; exact Finset.lcm_ne_zero_iff.2 hterm_ne
  have hai_dvd : a i ∣ L := by
    rw [hL]; exact Finset.dvd_lcm (b := 0) (Finset.mem_range.mpr hk1)
  have hu_le_L : a i ≤ L := Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr hLne) hai_dvd
  by_contra hcon
  push Not at hcon
  -- `hcon : a (i + k - 1) ≤ a i + a i / R`
  have hbound : (L.divisors.filter (fun d => a i ≤ d ∧ d ≤ a i + a i / R)).card ≤ C :=
    hC L (a i) R hai_pos hu_le_L hLR hR
  have hsub :
      (Finset.range k).image (fun j => a (i + j)) ⊆
        L.divisors.filter (fun d => a i ≤ d ∧ d ≤ a i + a i / R) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hjlt : j < k := Finset.mem_range.mp hj
    have hjle : j ≤ k - 1 := by omega
    have hik : i + (k - 1) = i + k - 1 := by omega
    have hx_le : a (i + j) ≤ a (i + k - 1) := by
      rw [← hik]; exact hmono.monotone (by omega)
    have hx_dvd : a (i + j) ∣ L := by rw [hL]; exact Finset.dvd_lcm hj
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hx_dvd, hLne⟩, hmono.monotone (Nat.le_add_right i j), le_trans hx_le hcon⟩
  have hcard : ((Finset.range k).image (fun j => a (i + j))).card = k := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro x _ y _ hxy
      exact Nat.add_left_cancel (hmono.injective hxy)
  have : k ≤ C := by
    calc k = ((Finset.range k).image (fun j => a (i + j))).card := hcard.symm
      _ ≤ (L.divisors.filter (fun d => a i ≤ d ∧ d ≤ a i + a i / R)).card :=
        Finset.card_le_card hsub
      _ ≤ C := hbound
  omega

/- ## 2. A geometric-cardinality lemma for finsets of naturals

If the values `u i` of a finite set of indices are separated by the factor `1 + t` in the sense
`i < i' ⇒ (1+t)·u i ≤ u i'`, all lie in `[A, B]`, then the set has at most
`log (B/A)/log (1+t) + 1` elements.  Established by induction on the maximum element. -/

theorem geom_card_le {T : Finset ℕ} {u : ℕ → ℕ} {A B t : ℝ}
    (hA : 0 < A) (ht : 0 < t) (hAB : A ≤ B)
    (hsep : ∀ i ∈ T, ∀ i' ∈ T, i < i' → (u i : ℝ) * (1 + t) ≤ (u i' : ℝ))
    (hlo : ∀ i ∈ T, A ≤ (u i : ℝ)) (hup : ∀ i ∈ T, (u i : ℝ) ≤ B) :
    (T.card : ℝ) ≤ Real.log (B / A) / Real.log (1 + t) + 1 := by
  have h1t : (0 : ℝ) < 1 + t := by linarith
  have hlog : (0 : ℝ) < Real.log (1 + t) := Real.log_pos (by linarith)
  have hlogA : (0 : ℝ) ≤ Real.log (B / A) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hA]; linarith
  suffices key : ∀ (T : Finset ℕ), (∀ i ∈ T, ∀ i' ∈ T, i < i' → (u i : ℝ) * (1 + t) ≤ (u i' : ℝ)) →
      (∀ i ∈ T, A ≤ (u i : ℝ)) → ∀ B : ℝ, A ≤ B → (∀ i ∈ T, (u i : ℝ) ≤ B) →
      (T.card : ℝ) ≤ Real.log (B / A) / Real.log (1 + t) + 1 by
    exact key T hsep hlo B hAB hup
  intro T
  induction T using Finset.induction_on_max with
  | empty =>
    intro _ _ B hAB _
    simp only [Finset.card_empty, Nat.cast_zero]
    have : (0 : ℝ) ≤ Real.log (B / A) := by
      apply Real.log_nonneg; rw [le_div_iff₀ hA]; linarith
    have h0 : (0 : ℝ) ≤ Real.log (B / A) / Real.log (1 + t) := div_nonneg this hlog.le
    linarith
  | insert a s hlt ih =>
    intro hsep hlo B hAB hup
    have ha_notmem : a ∉ s := by
      intro ha; exact absurd (hlt a ha) (lt_irrefl a)
    have hsep' : ∀ i ∈ s, ∀ i' ∈ s, i < i' → (u i : ℝ) * (1 + t) ≤ (u i' : ℝ) :=
      fun i hi i' hi' hlt' => hsep i (Finset.mem_insert_of_mem hi) i' (Finset.mem_insert_of_mem hi') hlt'
    have hlo' : ∀ i ∈ s, A ≤ (u i : ℝ) :=
      fun i hi => hlo i (Finset.mem_insert_of_mem hi)
    by_cases hne : s.Nonempty
    · have hm_sep : ∀ i ∈ s, (u i : ℝ) * (1 + t) ≤ (u a : ℝ) := by
        intro i hi
        exact hsep i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a s) (hlt i hi)
      have hup' : ∀ i ∈ s, (u i : ℝ) ≤ B / (1 + t) := by
        intro i hi
        have h1 := hm_sep i hi
        have h2 : (u a : ℝ) ≤ B := hup a (Finset.mem_insert_self a s)
        rw [le_div_iff₀ h1t]; linarith
      have hAB' : A ≤ B / (1 + t) := by
        obtain ⟨i, hi⟩ := hne
        exact le_trans (hlo' i hi) (hup' i hi)
      have ih' := ih hsep' hlo' (B / (1 + t)) hAB' hup'
      have hstep : Real.log (B / (1 + t) / A) = Real.log (B / A) - Real.log (1 + t) := by
        have hB : (0 : ℝ) < B := lt_of_lt_of_le hA hAB
        have h1tne : (1 + t) ≠ 0 := by linarith
        have hBA : (0 : ℝ) < B / A := div_pos hB hA
        have heq : B / (1 + t) / A = (B / A) / (1 + t) := by field_simp
        rw [heq, Real.log_div hBA.ne' h1tne]
      have hcard : ((insert a s).card : ℝ) = (s.card : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem ha_notmem]; push_cast; ring
      have hdiv : (Real.log (B / A) - Real.log (1 + t)) / Real.log (1 + t)
          = Real.log (B / A) / Real.log (1 + t) - 1 := by
        rw [sub_div, div_self hlog.ne']
      have hmain : (s.card : ℝ) ≤ Real.log (B / A) / Real.log (1 + t) := by
        rw [hstep, hdiv] at ih'
        linarith
      rw [hcard]
      linarith
    · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hempty
      rw [Finset.card_insert_of_notMem (Finset.notMem_empty a)]
      simp only [Finset.card_empty, Nat.cast_zero]
      have : (0 : ℝ) ≤ Real.log (B / A) := by
        apply Real.log_nonneg; rw [le_div_iff₀ hA]; linarith
      have h0 : (0 : ℝ) ≤ Real.log (B / A) / Real.log (1 + t) := div_nonneg this hlog.le
      linarith

/- ## 3. Two real-analysis estimates -/

/-- `log (1 + 1/R) ≥ 1/(2R)` for `R ≥ 2`. -/
theorem log_one_add_inv_ge {R : ℕ} (hR : 2 ≤ R) :
    (1 : ℝ) / (2 * R) ≤ Real.log (1 + 1 / (R : ℝ)) := by
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (le_trans (by norm_num) hR)
  have hRpos : (0 : ℝ) < (R : ℝ) := by linarith
  set t : ℝ := 1 / (R : ℝ) with ht_def
  have htpos : (0 : ℝ) < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht_def, div_le_one hRpos]; linarith
  have h1t : (0 : ℝ) < 1 + t := by linarith
  -- `log (1+t) ≥ t/(1+t)` from `log x ≤ x - 1` at `x = 1/(1+t)`
  have hlow : t / (1 + t) ≤ Real.log (1 + t) := by
    have hpos : (0 : ℝ) < (1 + t)⁻¹ := by positivity
    have h := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_inv] at h
    have hval : (1 + t)⁻¹ - 1 = -(t / (1 + t)) := by
      field_simp
      ring
    rw [hval] at h
    linarith
  have hhalf : t / 2 ≤ t / (1 + t) := by
    have h2 : (1 : ℝ) / 2 ≤ 1 / (1 + t) := by
      rw [le_div_iff₀ h1t]; linarith
    calc t / 2 = t * (1 / 2) := by ring
      _ ≤ t * (1 / (1 + t)) := mul_le_mul_of_nonneg_left h2 htpos.le
      _ = t / (1 + t) := by ring
  rw [ht_def] at *
  have : (1 : ℝ) / (2 * (R : ℝ)) = (1 / (R : ℝ)) / 2 := by ring
  rw [this]
  linarith

/-- `log (2^m) = m log 2` and `log 2 ≤ 1`. -/
theorem log_two_pow_le (m : ℕ) : Real.log (((2 : ℕ) ^ m : ℕ) : ℝ) ≤ m := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hm : (0 : ℝ) ≤ (m : ℝ) := by positivity
  calc (m : ℝ) * Real.log 2 ≤ (m : ℝ) * 1 := by
        exact mul_le_mul_of_nonneg_left hlog2 hm
    _ = (m : ℝ) := mul_one _


/- ## 4. Elementary arithmetic: exponential beats linear, and a Nat-division cast -/

lemma pow_sq_le_two_pow : ∀ q : ℕ, 4 ≤ q → q ^ 2 ≤ 2 ^ q := by
  intro q hq
  induction q with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 4 with hn | hn
    · have h4 : n = 3 := by omega
      subst h4
      norm_num
    · have ih' := ih hn
      have h2 : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
      have h3 : (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      nlinarith

lemma linear_lt_two_pow (N m : ℕ) (h4 : 4 ≤ m) (hN : N < m) : N * m < 2 ^ m := by
  have hsq : m ^ 2 ≤ 2 ^ m := pow_sq_le_two_pow m h4
  have hm : 0 < m := by omega
  nlinarith

/-- The explicit threshold of `arith_bound`. -/
def Mbound (C d : ℕ) : ℕ := 2 * d * (24 * d * (C + 1) + 4) + 1

/-- `∀ m ≥ Mbound C d, 6(C+1)·m < 2^(m/(2d))`. -/
lemma arith_bound (C d : ℕ) (hd : 1 ≤ d) :
    ∀ m ≥ Mbound C d, 6 * (C + 1) * m < 2 ^ (m / (2 * d)) := by
  intro m hm
  have hMdef : Mbound C d = 2 * d * (24 * d * (C + 1) + 4) + 1 := rfl
  rw [hMdef] at hm
  have hd0 : 0 < 2 * d := by omega
  have hq4 : 4 ≤ m / (2 * d) := by
    rw [Nat.le_div_iff_mul_le hd0]
    calc 4 * (2 * d) = (2 * d) * 4 := Nat.mul_comm _ _
      _ ≤ (2 * d) * (24 * d * (C + 1) + 4) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ m := by omega
  have hqN' : 24 * d * (C + 1) + 1 ≤ m / (2 * d) := by
    rw [Nat.le_div_iff_mul_le hd0]
    calc (24 * d * (C + 1) + 1) * (2 * d) = (2 * d) * (24 * d * (C + 1) + 1) := Nat.mul_comm _ _
      _ ≤ (2 * d) * (24 * d * (C + 1) + 4) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ m := by omega
  have hqN : 24 * d * (C + 1) < m / (2 * d) := by omega
  set q : ℕ := m / (2 * d) with hqdef
  have hq1 : 1 ≤ q := by omega
  have hdec : m = 2 * d * q + m % (2 * d) := (Nat.div_add_mod m (2 * d)).symm
  have hmod : m % (2 * d) < 2 * d := Nat.mod_lt _ hd0
  have hmlt : m < 2 * d * (q + 1) := by
    have he : 2 * d * (q + 1) = 2 * d * q + 2 * d := by ring
    omega
  have hmain : 24 * d * (C + 1) * q < 2 ^ q := linear_lt_two_pow _ _ hq4 hqN
  have hcpos : 0 < 6 * (C + 1) := by omega
  have h1 : 6 * (C + 1) * m < 6 * (C + 1) * (2 * d * (q + 1)) :=
    Nat.mul_lt_mul_of_pos_left hmlt hcpos
  have h2 : 6 * (C + 1) * (2 * d * (q + 1)) = 12 * d * (C + 1) * (q + 1) := by ring
  have hq2 : q + 1 ≤ 2 * q := by omega
  have h3 : 12 * d * (C + 1) * (q + 1) ≤ 12 * d * (C + 1) * (2 * q) :=
    Nat.mul_le_mul_left _ hq2
  have h4 : 12 * d * (C + 1) * (2 * q) = 24 * d * (C + 1) * q := by ring
  omega

/-- `n/k ≤ ⌊n/k⌋ + 1` as reals, for `k ≥ 1`. -/
lemma div_cast_le (n k : ℕ) (hk : 1 ≤ k) : (n : ℝ) / (k : ℝ) ≤ ((n / k : ℕ) : ℝ) + 1 := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
  have h2 : n % k < k := Nat.mod_lt _ hk
  have h3 : (n : ℝ) = (k : ℝ) * ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) := by
    have := congrArg (fun t : ℕ => (t : ℝ)) h1
    push_cast at this ⊢
    linarith
  have h4 : ((n % k : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast h2
  rw [div_le_iff₀ hk0]
  nlinarith


/- ## 5. The packing bridge: `ClusterHyp → BridgeHyp` -/

/-- Two indices in the same residue class mod `k` are at least `k` apart. -/
lemma add_k_le_of_mod_eq {i i' k r : ℕ} (hri : i % k = r) (hri' : i' % k = r)
    (hlt : i < i') : i + k ≤ i' := by
  have h : i ≡ i' [MOD k] := by rw [Nat.ModEq, hri, hri']
  have hdvdZ : (k : ℤ) ∣ ((i' : ℤ) - (i : ℤ)) := h.dvd
  have hcast : ((i' - i : ℕ) : ℤ) = (i' : ℤ) - (i : ℤ) := by
    push_cast [Nat.cast_sub (le_of_lt hlt)]
    ring
  rw [← hcast] at hdvdZ
  have hdvd : k ∣ i' - i := by exact_mod_cast hdvdZ
  have hpos : 0 < i' - i := by omega
  have hle := Nat.le_of_dvd hpos hdvd
  omega

end E873H1

open Filter
open scoped Classical
open E873H1 in
theorem OMA.solution : OMA.R_Erdos873_erdos_873_R2.H1 := by
  intro hCl a d ha0 hmono hd1
  obtain ⟨C, hC⟩ := hCl (2 * d) (by omega)
  have hM := arith_bound C d hd1
  refine ⟨C + 1, eventually_atTop.2 ⟨max (Mbound C d) 1, ?_⟩⟩
  intro m hm
  set q : ℕ := m / (2 * d) with hqdef
  set R : ℕ := 2 ^ (q + 1) with hRdef
  set k : ℕ := C + 1 with hkdef
  have hM_le : Mbound C d ≤ m := le_trans (le_max_left _ 1) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right _ 1) hm
  have hd0 : 0 < 2 * d := by omega
  have hk1 : 1 ≤ k := by omega
  have hkC : C < k := by omega
  have harith : 6 * (C + 1) * m < 2 ^ q := hM m hM_le
  have hq4 : 4 ≤ q := by
    rw [hqdef, Nat.le_div_iff_mul_le hd0]
    have hMdef : Mbound C d = 2 * d * (24 * d * (C + 1) + 4) + 1 := rfl
    calc 4 * (2 * d) = (2 * d) * 4 := Nat.mul_comm _ _
      _ ≤ (2 * d) * (24 * d * (C + 1) + 4) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ Mbound C d := by omega
      _ ≤ m := hM_le
  have hR2 : 2 ≤ R := by
    rw [hRdef]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hRpos : 0 < R := by omega
  -- `2^m ≤ R^(2d)`
  have hRpow : 2 ^ m ≤ R ^ (2 * d) := by
    have hdec : m = 2 * d * q + m % (2 * d) := (Nat.div_add_mod m (2 * d)).symm
    have hmod : m % (2 * d) < 2 * d := Nat.mod_lt _ hd0
    have hmle : m ≤ 2 * d * (q + 1) := by
      have he : 2 * d * (q + 1) = 2 * d * q + 2 * d := by ring
      omega
    calc 2 ^ m ≤ 2 ^ (2 * d * (q + 1)) := Nat.pow_le_pow_right (by norm_num) hmle
      _ = (2 ^ (q + 1)) ^ (2 * d) := by
          rw [← Nat.pow_mul]
          congr 1
          ring
      _ = R ^ (2 * d) := by rw [hRdef]
  -- the good-start set
  set S : Finset ℕ := (Finset.range (2 ^ m)).filter
    (fun i => (Finset.range k).lcm (fun j => a (i + j)) < 2 ^ m) with hSdef
  have hai_pos : ∀ i, 0 < a i := fun i =>
    lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le i))
  have hlcm_pos : ∀ i, 0 < (Finset.range k).lcm (fun j => a (i + j)) := by
    intro i
    have hne : (Finset.range k).lcm (fun j => a (i + j)) ≠ 0 := by
      rw [Finset.lcm_ne_zero_iff]
      intro j _
      exact (hai_pos (i + j)).ne'
    exact Nat.pos_of_ne_zero hne
  -- residue-class decomposition of `S`
  have hmaps : Set.MapsTo (fun i : ℕ => i % k) (↑S : Set ℕ) (↑(Finset.range k) : Set ℕ) := by
    intro i _
    simp only [Finset.mem_coe, Finset.mem_range]
    exact Nat.mod_lt _ (by omega)
  have hdecomp : S.card = ∑ r ∈ Finset.range k, (S.filter (fun i => i % k = r)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  -- per class geometric bound
  have hfiber : ∀ r ∈ Finset.range k,
      ((S.filter (fun i => i % k = r)).card : ℝ) ≤ 3 * (m : ℝ) * (R : ℝ) := by
    intro r hr
    set T : Finset ℕ := S.filter (fun i => i % k = r) with hTdef
    have hsep : ∀ i ∈ T, ∀ i' ∈ T, i < i' → (a i : ℝ) * (1 + 1 / (R : ℝ)) ≤ (a i' : ℝ) := by
      intro i hi i' hi' hlt
      simp only [hTdef, Finset.mem_filter] at hi hi'
      obtain ⟨hiS, hri⟩ := hi
      obtain ⟨hi'S, hri'⟩ := hi'
      simp only [hSdef, Finset.mem_filter] at hiS hi'S
      obtain ⟨_, hgoodi⟩ := hiS
      obtain ⟨_, _⟩ := hi'S
      have hik : i + k ≤ i' := add_k_le_of_mod_eq hri hri' hlt
      have hLR : (Finset.range k).lcm (fun j => a (i + j)) ≤ R ^ (2 * d) :=
        le_trans (le_of_lt hgoodi) hRpow
      have hspan := span_of_cluster (a := a) (e := 2 * d) (C := C) hC ha0 hmono
        (k := k) (i := i) (R := R) hR2 hkC hLR
      have hspan1 : a i + a i / R + 1 ≤ a (i + k - 1) := by omega
      have hspanR : (a i : ℝ) + ((a i / R : ℕ) : ℝ) + 1 ≤ (a (i + k - 1) : ℝ) := by
        exact_mod_cast hspan1
      have hdivR : (a i : ℝ) / (R : ℝ) ≤ ((a i / R : ℕ) : ℝ) + 1 :=
        div_cast_le (a i) R (by omega)
      have hmonoR : (a (i + k - 1) : ℝ) ≤ (a i' : ℝ) := by
        have hle : i + k - 1 ≤ i' := by omega
        exact_mod_cast hmono.monotone hle
      have h1 : (a i : ℝ) * (1 + 1 / (R : ℝ)) = (a i : ℝ) + (a i : ℝ) / (R : ℝ) := by
        field_simp
      rw [h1]
      linarith
    have hlo : ∀ i ∈ T, (1 : ℝ) ≤ (a i : ℝ) := by
      intro i _
      have h1 : 1 ≤ a i := le_trans ha0 (hmono.monotone (Nat.zero_le i))
      exact_mod_cast h1
    have hup : ∀ i ∈ T, (a i : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      intro i hi
      simp only [hTdef, Finset.mem_filter] at hi
      obtain ⟨hiS, _⟩ := hi
      simp only [hSdef, Finset.mem_filter] at hiS
      obtain ⟨_, hgoodi⟩ := hiS
      have hdvd : a i ∣ (Finset.range k).lcm (fun j => a (i + j)) :=
        Finset.dvd_lcm (b := 0) (Finset.mem_range.mpr hk1)
      have hle : a i ≤ (Finset.range k).lcm (fun j => a (i + j)) :=
        Nat.le_of_dvd (hlcm_pos i) hdvd
      have : a i < 2 ^ m := lt_of_le_of_lt hle hgoodi
      exact_mod_cast le_of_lt this
    have hAB : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      have hpos : 0 < 2 ^ m := pow_pos (by norm_num) m
      have : 1 ≤ 2 ^ m := hpos
      exact_mod_cast this
    have ht : (0 : ℝ) < 1 / (R : ℝ) := by positivity
    have hgeom := geom_card_le (T := T) (u := a) (A := 1)
      (B := ((2 ^ m : ℕ) : ℝ)) (t := 1 / (R : ℝ))
      (hA := by norm_num) (ht := ht) (hAB := hAB) (hsep := hsep) (hlo := hlo) (hup := hup)
    have hlogbound : Real.log (((2 ^ m : ℕ) : ℝ)) / Real.log (1 + 1 / (R : ℝ))
        ≤ 2 * (m : ℝ) * (R : ℝ) := by
      have h1 : Real.log (((2 ^ m : ℕ) : ℝ)) ≤ (m : ℝ) := log_two_pow_le m
      have h2 : (1 : ℝ) / (2 * (R : ℝ)) ≤ Real.log (1 + 1 / (R : ℝ)) := log_one_add_inv_ge hR2
      have h3 : (0 : ℝ) < (1 : ℝ) / (2 * (R : ℝ)) := by positivity
      have h4 : (0 : ℝ) < Real.log (1 + 1 / (R : ℝ)) := lt_of_lt_of_le h3 h2
      have h5 : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hRpos
      rw [div_le_iff₀ h4]
      have h6 : (2 * (m : ℝ) * (R : ℝ)) * ((1 : ℝ) / (2 * (R : ℝ))) = (m : ℝ) := by
        field_simp
      nlinarith [h1, h2, h5, h6]
    have hfin : Real.log (((2 ^ m : ℕ) : ℝ)) / Real.log (1 + 1 / (R : ℝ)) + 1
        ≤ 3 * (m : ℝ) * (R : ℝ) := by
      have hmR : (1 : ℝ) ≤ (m : ℝ) * (R : ℝ) := by
        have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have h2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
        nlinarith
      nlinarith [hlogbound, hmR]
    have hlog2 : Real.log ((((2 ^ m : ℕ) : ℝ)) / 1) = Real.log (((2 ^ m : ℕ) : ℝ)) := by
      rw [div_one]
    rw [hlog2] at hgeom
    exact le_trans hgeom hfin
  have hS_le : (S.card : ℝ) ≤ (k : ℝ) * (3 * (m : ℝ) * (R : ℝ)) := by
    rw [hdecomp]
    push_cast
    calc (∑ r ∈ Finset.range k, ((S.filter (fun i => i % k = r)).card : ℝ))
        ≤ ∑ r ∈ Finset.range k, 3 * (m : ℝ) * (R : ℝ) :=
          Finset.sum_le_sum (fun r hr => hfiber r hr)
      _ = (k : ℝ) * (3 * (m : ℝ) * (R : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- final geometric comparison
  have hkval : (k : ℝ) = (C : ℝ) + 1 := by
    rw [hkdef]; push_cast; ring
  have hRval : (R : ℝ) = (2 : ℝ) ^ q * 2 := by
    rw [hRdef, pow_succ]
    push_cast
    ring
  have harithR : (2 : ℝ) ^ q * 2 * 3 * ((C : ℝ) + 1) * (m : ℝ) < ((2 : ℝ) ^ q) * ((2 : ℝ) ^ q) := by
    have h1 : ((6 * (C + 1) * m : ℕ) : ℝ) < ((2 ^ q : ℕ) : ℝ) := by exact_mod_cast harith
    push_cast at h1
    have hApos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    have hkey := mul_lt_mul_of_pos_left h1 hApos
    nlinarith [hkey]
  have hrpow : ((2 : ℝ) ^ q) * ((2 : ℝ) ^ q) ≤ ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    have hqd : ((2 : ℝ) ^ q) * ((2 : ℝ) ^ q) = (2 : ℝ) ^ ((2 * q : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, ← pow_add]
      ring_nf
    rw [hqd]
    have hbase : ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) = (2 : ℝ) ^ ((m : ℝ) / (d : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      field_simp
    rw [hbase]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    have hd0' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hd1)
    rw [le_div_iff₀ hd0']
    have hdec : m = 2 * d * q + m % (2 * d) := (Nat.div_add_mod m (2 * d)).symm
    have h2 : 2 * d * q ≤ m := by
      rw [hdec]; exact Nat.le_add_right _ _
    have h3 : (2 * q) * d ≤ m := by
      have he : (2 * q) * d = 2 * d * q := by ring
      rw [he]; exact h2
    have h4 : ((2 * q : ℕ) : ℝ) * (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3
    push_cast at h4 ⊢
    linarith
  have hfinal : (k : ℝ) * (3 * (m : ℝ) * (R : ℝ)) < ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    rw [hkval, hRval]
    nlinarith [harithR, hrpow]
  exact lt_of_le_of_lt hS_le hfinal
