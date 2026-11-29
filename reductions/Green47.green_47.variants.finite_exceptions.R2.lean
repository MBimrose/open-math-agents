import FormalConjectures.GreensOpenProblems.«47»

-- Reduction Green47.green_47.variants.finite_exceptions.R2 of Green's Open Problem 47 — finite exceptions
-- Credit: @MBimrose
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction R2 of Green's Problem 47 (finite-exception variant)

Proved inside this file (no hypotheses): `finite_exceptions_two_cosets`, the full statement for
every set `A ⊆ {x^2} ∪ {c*y^2}` with `c` not a perfect square (Jacobi symbols, a Mertens-type
bound for primes in a residue class, Brun's pure sieve), together with transfer lemmas showing
that the hypothesis and the conclusion of the target behave well under affine maps
`a ↦ m*a + b` and finite exceptions.

Remaining steps:
* `H1` (structure): a non-sparse admissible set becomes, after an affine map and up to finitely
  many exceptions, a subset of finitely many square cosets `{c*y^2}`, `c ∈ C`.
* `H2` (few cosets): an admissible subset of finitely many square cosets is sparse, or after a
  dilation `a ↦ d*a` lies, up to finitely many exceptions, in two square cosets.

`main` combines them with `finite_exceptions_two_cosets`.
-/

namespace OMA.R_Green47_green_47_variants_finite_exceptions_R2

section part_A

lemma nrc_sq_of_even (c : ℕ) (hc : c ≠ 0) (h : ∀ p, Even (c.factorization p)) :
    IsSquare c := by
  set g : ℕ →₀ ℕ := Finsupp.mapRange (fun k => k / 2) (by simp) c.factorization with hg
  have hgp : ∀ p ∈ g.support, p.Prime := by
    intro p hp
    have : p ∈ c.factorization.support := by
      rw [Finsupp.mem_support_iff] at hp ⊢
      intro h0; apply hp; simp [hg, h0]
    exact Nat.prime_of_mem_primeFactors (by simpa using this)
  set m := g.prod (fun p k => p ^ k) with hm
  have hmf : m.factorization = g := Nat.prod_pow_factorization_eq_self hgp
  have hm0 : m ≠ 0 := by
    rw [hm, Finsupp.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (hgp p hp).ne_zero
  refine ⟨m, ?_⟩
  apply Nat.eq_of_factorization_eq hc (by positivity)
  intro p
  rw [Nat.factorization_mul hm0 hm0, hmf]
  simp only [Finsupp.add_apply, hg, Finsupp.mapRange_apply]
  obtain ⟨k, hk⟩ := h p
  omega

lemma nrc_exists_prime (c : ℕ) (hc : ¬ IsSquare c) :
    c ≠ 0 ∧ ∃ r : ℕ, r.Prime ∧ Odd (c.factorization r) := by
  have hc0 : c ≠ 0 := by rintro rfl; exact hc ⟨0, by simp⟩
  refine ⟨hc0, ?_⟩
  by_contra hne
  push Not at hne
  apply hc
  apply nrc_sq_of_even c hc0
  intro p
  by_cases hp : p.Prime
  · exact Nat.not_odd_iff_even.mp (hne p hp)
  · simp [Nat.factorization_eq_zero_of_not_prime c hp]

lemma nrc_jac_congr {b b' n : ℕ} (h : b ≡ b' [MOD n]) :
    jacobiSym (b : ℤ) n = jacobiSym (b' : ℤ) n := by
  rw [jacobiSym.mod_left, jacobiSym.mod_left (b' : ℤ)]
  congr 1
  rw [← Int.natCast_mod, ← Int.natCast_mod, h]

lemma nrc_coprime_of_modEq_one {b w : ℕ} (h : b ≡ 1 [MOD w]) : Nat.Coprime b w := by
  have := Nat.ModEq.gcd_eq h
  simpa [Nat.Coprime] using this

lemma nrc_case_two (c v w : ℕ) (hv : Odd v) (hw : Odd w) (hcw : c = 2 ^ v * w) :
    ∃ b : ℕ, Odd b ∧ Nat.Coprime b c ∧ jacobiSym c b = -1 := by
  have hcop : Nat.Coprime 8 w := by
    have : Nat.Coprime 2 w := (Nat.coprime_two_left).mpr hw
    simpa using Nat.Coprime.pow_left 3 this
  obtain ⟨b, hb8, hbw⟩ := Nat.chineseRemainder hcop 5 1
  have hb8' : b % 8 = 5 := hb8
  have hbodd : Odd b := by rw [Nat.odd_iff]; omega
  refine ⟨b, hbodd, ?_, ?_⟩
  · rw [hcw]
    exact Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_two_right).mpr hbodd))
      (nrc_coprime_of_modEq_one hbw)
  · have h2 : jacobiSym 2 b = -1 := by
      rw [jacobiSym.at_two hbodd, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hb8']
      omega
    have hwj : jacobiSym (w : ℤ) b = 1 := by
      rw [← jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hw,
        nrc_jac_congr hbw]
      simp
    rw [hcw]; push_cast
    rw [jacobiSym.mul_left, jacobiSym.pow_left, h2, hwj, hv.neg_one_pow]
    norm_num

lemma nrc_case_odd (c r v w : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hv : Odd v) (hw0 : w ≠ 0)
    (hrw : ¬ r ∣ w) (hcw : c = r ^ v * w) :
    ∃ b : ℕ, Odd b ∧ Nat.Coprime b c ∧ jacobiSym c b = -1 := by
  haveI : Fact r.Prime := ⟨hr⟩
  have hrodd : Odd r := hr.odd_of_ne_two hr2
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod r) (by rw [ZMod.ringChar_zmod_n]; exact hr2)
  set g := x.val with hg
  have hgx : (g : ZMod r) = x := ZMod.natCast_zmod_val x
  have hgj : jacobiSym (g : ℤ) r = -1 := by
    rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
    push_cast; rw [hgx]; exact hx
  have hcop : Nat.Coprime (8 * w) r := by
    apply Nat.Coprime.mul_left
    · have : Nat.Coprime 2 r := (Nat.coprime_two_left).mpr hrodd
      simpa using Nat.Coprime.pow_left 3 this
    · exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrw))
  obtain ⟨b, hb8, hbr⟩ := Nat.chineseRemainder hcop 1 g
  have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr hw0
  have hb8' : b % (8 * w) = 1 := by
    have : b % (8 * w) = 1 % (8 * w) := hb8
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  have hb4 : b % (4 * w) = 1 := by
    rw [← Nat.mod_mod_of_dvd b (show 4 * w ∣ 8 * w from ⟨2, by ring⟩), hb8']
    exact Nat.mod_eq_of_lt (by omega)
  have hb4' : b % 4 = 1 := by
    rw [← Nat.mod_mod_of_dvd b (show 4 ∣ 4 * w from ⟨w, rfl⟩), hb4]
  have hbodd : Odd b := by rw [Nat.odd_iff]; omega
  have hbw : b ≡ 1 [MOD w] := Nat.ModEq.of_mul_left 8 hb8
  have hrb : ¬ r ∣ b := by
    intro hd
    have h0 : (b : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff b r).mpr hd
    have h1 : (b : ZMod r) = (g : ZMod r) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hbr
    apply hx
    rw [← hgx, ← h1, h0]
    exact ⟨0, by simp⟩
  refine ⟨b, hbodd, ?_, ?_⟩
  · rw [hcw]
    exact Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrb)))
      (nrc_coprime_of_modEq_one hbw)
  · have h2 : jacobiSym (r : ℤ) b = -1 := by
      rw [← jacobiSym.quadratic_reciprocity_one_mod_four hb4' hrodd, nrc_jac_congr hbr, hgj]
    have hwj : jacobiSym (w : ℤ) b = 1 := by
      rw [jacobiSym.mod_right' w hbodd, hb4, jacobiSym.one_right]
    rw [hcw]; push_cast
    rw [jacobiSym.mul_left, jacobiSym.pow_left, h2, hwj, hv.neg_one_pow]
    norm_num

lemma nrc_exists_b (c : ℕ) (hc : ¬ IsSquare c) :
    ∃ b : ℕ, Odd b ∧ Nat.Coprime b c ∧ jacobiSym c b = -1 := by
  obtain ⟨hc0, r, hr, hv⟩ := nrc_exists_prime c hc
  have hcw := (Nat.ordProj_mul_ordCompl_eq_self c r).symm
  have hrw := Nat.not_dvd_ordCompl hr hc0
  have hw0 : c / r ^ c.factorization r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hcw; exact hc0 hcw
  by_cases hr2 : r = 2
  · subst hr2
    refine nrc_case_two c _ _ hv ?_ hcw
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]; exact hrw
  · exact nrc_case_odd c r _ _ hr hr2 hv hw0 hrw hcw

/-- For a non-square `c` there is a residue class of primes on which `c` is a non-residue. -/
theorem exists_nonresidue_class (c : ℕ) (hc : ¬ IsSquare c) :
    ∃ q : ℕ, q ≠ 0 ∧ ∃ a : ZMod q, IsUnit a ∧
      ∀ p : ℕ, p.Prime → (p : ZMod q) = a → ¬ IsSquare ((c : ZMod p)) := by
  obtain ⟨hc0, -⟩ := nrc_exists_prime c hc
  obtain ⟨b, hbodd, hbc, hbj⟩ := nrc_exists_b c hc
  refine ⟨4 * c, by omega, (b : ZMod (4 * c)), ?_, ?_⟩
  · rw [ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.mul_right _ hbc
    have := Nat.Coprime.pow_right 2 ((Nat.coprime_two_right).mpr hbodd)
    simpa using this
  · intro p hp hpb
    have hmod : p % (4 * c) = b % (4 * c) := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hpb
    have hpodd : Odd p := by
      rcases hp.eq_two_or_odd' with h | h
      · exfalso
        subst h
        have h1 := congrArg (· % 2) hmod
        simp only [Nat.mod_mod_of_dvd _ (show 2 ∣ 4 * c from ⟨2 * c, by ring⟩)] at h1
        rw [Nat.odd_iff] at hbodd
        omega
      · exact h
    haveI : Fact p.Prime := ⟨hp⟩
    have hj : jacobiSym (c : ℤ) p = -1 := by
      rw [jacobiSym.mod_right' c hpodd, hmod, ← jacobiSym.mod_right' c hbodd, hbj]
    have := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp hj
    simpa using this

end part_A

section part_B

open ArithmeticFunction ArithmeticFunction.vonMangoldt Filter

section prs

variable {q : ℕ} [NeZero q] {a : ZMod q}

lemma prs_summable (a : ZMod q) {x : ℝ} (hx : 1 < x) :
    Summable fun n : ℕ => residueClass a n / (n : ℝ) ^ x :=
  LSeries.summable_real_of_abscissaOfAbsConv_lt <|
    (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| mod_cast hx

open Complex LSeries DirichletCharacter in
lemma prs_upper (ha : IsUnit a) :
    ∃ C : ℝ, ∀ {x : ℝ} (_ : x ∈ Set.Ioc 1 2),
      ∑' n, residueClass a n / (n : ℝ) ^ x ≤ (q.totient : ℝ)⁻¹ / (x - 1) + C := by
  have H {x : ℝ} (hx : 1 < x) :
      ∑' n, residueClass a n / (n : ℝ) ^ x =
        (LFunctionResidueClassAux a x).re + (q.totient : ℝ)⁻¹ / (x - 1) := by
    refine ofReal_injective ?_
    simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
      ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
    simp_rw [← LFunctionResidueClassAux_real ha hx,
      eqOn_LFunctionResidueClassAux ha <| Set.mem_ofPred.mpr (ofReal_re x ▸ hx), sub_add_cancel,
      LSeries, term]
    refine tsum_congr fun n ↦ ?_
    split_ifs with hn
    · simp only [hn, residueClass_apply_zero, ofReal_zero, zero_div]
    · rfl
  have : ContinuousOn (fun x : ℝ ↦ (LFunctionResidueClassAux a x).re) (Set.Icc 1 2) :=
    continuous_re.continuousOn.comp (t := Set.univ) (continuousOn_LFunctionResidueClassAux a)
      (fun ⦃x⦄ a ↦ trivial) |>.comp continuous_ofReal.continuousOn fun x hx ↦ by
        simpa only [Set.mem_ofPred_eq, ofReal_re] using hx.1
  obtain ⟨C, hC⟩ := bddAbove_def.mp <| IsCompact.bddAbove_image isCompact_Icc this
  replace hC {x : ℝ} (hx : x ∈ Set.Icc 1 2) : (LFunctionResidueClassAux a x).re ≤ C :=
    hC (LFunctionResidueClassAux a x).re <|
      Set.mem_image_of_mem (fun x : ℝ ↦ (LFunctionResidueClassAux a x).re) hx
  refine ⟨C, fun {x} hx ↦ ?_⟩
  rw [H hx.1]
  have := hC (Set.mem_Icc_of_Ioc hx)
  linarith

lemma prs_pt (a : ZMod q) (N : ℕ) {s ε : ℝ} (hs : 1 ≤ s) (hε : 0 ≤ ε)
    (h4 : 4 ≤ (N : ℝ) ^ ε) (n : ℕ) :
    residueClass a n / (n : ℝ) ^ (s + ε) ≤
      (if n ∈ Finset.range (N + 1) then residueClass a n / n else 0) +
        1 / 4 * (residueClass a n / (n : ℝ) ^ s) := by
  have hf := residueClass_nonneg a n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hs0 : 0 ≤ residueClass a n / (n : ℝ) ^ s := by positivity
  split_ifs with hmem
  · have h1 : (n : ℝ) ≤ (n : ℝ) ^ (s + ε) := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have : residueClass a n / (n : ℝ) ^ (s + ε) ≤ residueClass a n / n :=
      div_le_div_of_nonneg_left hf hn0 h1
    linarith
  · have hNn : (N : ℝ) ≤ n := by
      simp only [Finset.mem_range, not_lt] at hmem
      exact_mod_cast (show N ≤ n by omega)
    have h4' : 4 ≤ (n : ℝ) ^ ε := h4.trans (Real.rpow_le_rpow (by positivity) hNn hε)
    rw [Real.rpow_add hn0, zero_add, ← div_div]
    calc residueClass a n / (n : ℝ) ^ s / (n : ℝ) ^ ε
        ≤ residueClass a n / (n : ℝ) ^ s / 4 :=
          div_le_div_of_nonneg_left hs0 (by norm_num) h4'
      _ = _ := by ring

lemma prs_tsum_le (a : ZMod q) (N : ℕ) {s ε : ℝ} (hs : 1 < s) (hε : 0 ≤ ε)
    (h4 : 4 ≤ (N : ℝ) ^ ε) :
    ∑' n, residueClass a n / (n : ℝ) ^ (s + ε) ≤
      (∑ n ∈ Finset.range (N + 1), residueClass a n / (n : ℝ)) +
        1 / 4 * ∑' n, residueClass a n / (n : ℝ) ^ s := by
  have hS1 := prs_summable a (show 1 < s + ε by linarith)
  have hS2 := prs_summable a hs
  have hz : ∀ n ∉ Finset.range (N + 1),
      (if n ∈ Finset.range (N + 1) then residueClass a n / (n : ℝ) else 0) = 0 :=
    fun n hn => by simp only [hn, if_false]
  have hfin : Summable fun n =>
      (if n ∈ Finset.range (N + 1) then residueClass a n / (n : ℝ) else 0) :=
    summable_of_ne_finset_zero hz
  have hfin' : ∑' n, (if n ∈ Finset.range (N + 1) then residueClass a n / (n : ℝ) else 0)
      = ∑ n ∈ Finset.range (N + 1), residueClass a n / (n : ℝ) := by
    rw [tsum_eq_sum hz]
    exact Finset.sum_congr rfl (fun n hn => by simp only [hn, if_true])
  calc _ ≤ ∑' n, ((if n ∈ Finset.range (N + 1) then residueClass a n / (n : ℝ) else 0) +
          1 / 4 * (residueClass a n / (n : ℝ) ^ s)) :=
        Summable.tsum_le_tsum (prs_pt a N hs.le hε h4) hS1 (hfin.add (hS2.mul_left _))
    _ = _ := by rw [Summable.tsum_add hfin (hS2.mul_left _), tsum_mul_left, hfin']

lemma prs_Npos {N : ℕ} {c : ℝ} (hc : 0 < c) (hN : c ≤ Real.log N) : (0 : ℝ) < N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp at hN; linarith
  · exact_mod_cast h

lemma prs_g_lower (ha : IsUnit a) : ∃ C : ℝ, ∀ N : ℕ, 6 ≤ Real.log N →
    (q.totient : ℝ)⁻¹ * Real.log N / 12 - C ≤
      ∑ n ∈ Finset.range (N + 1), residueClass a n / (n : ℝ) := by
  obtain ⟨C0, hC0⟩ := LSeries_residueClass_lower_bound ha
  obtain ⟨C1, hC1⟩ := prs_upper ha
  refine ⟨C0 + C1 / 4, fun N hN => ?_⟩
  have hL : 0 < Real.log N := by linarith
  have hε : 0 < 3 / Real.log N := by positivity
  have hε2 : 3 / Real.log N ≤ 1 / 2 := by rw [div_le_iff₀ hL]; linarith
  have hNpos : (0 : ℝ) < N := prs_Npos (by norm_num : (0:ℝ) < 6) hN
  have h4 : 4 ≤ (N : ℝ) ^ (3 / Real.log N) := by
    rw [Real.rpow_def_of_pos hNpos, show Real.log N * (3 / Real.log N) = 3 by field_simp]
    have := Real.add_one_le_exp 3; linarith
  have key := prs_tsum_le a N (s := 1 + 3 / Real.log N) (by linarith) hε.le h4
  have hl := hC0 (x := 1 + 3 / Real.log N + 3 / Real.log N) ⟨by linarith, by linarith⟩
  have hu := hC1 (x := 1 + 3 / Real.log N) ⟨by linarith, by linarith⟩
  have e1 : (q.totient : ℝ)⁻¹ / (1 + 3 / Real.log N + 3 / Real.log N - 1) =
      (q.totient : ℝ)⁻¹ * Real.log N / 6 := by
    rw [show (1 + 3 / Real.log N + 3 / Real.log N - 1) = 6 / Real.log N by ring,
      div_div_eq_mul_div]
  have e2 : (q.totient : ℝ)⁻¹ / (1 + 3 / Real.log N - 1) =
      (q.totient : ℝ)⁻¹ * Real.log N / 3 := by
    rw [show (1 + 3 / Real.log N - 1) = 3 / Real.log N by ring, div_div_eq_mul_div]
  rw [e1] at hl
  rw [e2] at hu
  linarith

lemma prs_g_upper (ha : IsUnit a) : ∃ C : ℝ, ∀ N : ℕ, 1 ≤ Real.log N →
    ∑ n ∈ Finset.range (N + 1), residueClass a n / (n : ℝ) ≤
      3 * ((q.totient : ℝ)⁻¹ * Real.log N) + C := by
  obtain ⟨C1, hC1⟩ := prs_upper ha
  refine ⟨3 * C1, fun N hN => ?_⟩
  have hL : 0 < Real.log N := by linarith
  have hNpos : (0 : ℝ) < N := prs_Npos (by norm_num : (0:ℝ) < 1) hN
  have hε : 0 < 1 / Real.log N := by positivity
  have hε1 : 1 / Real.log N ≤ 1 := by rw [div_le_iff₀ hL]; linarith
  have he : (N : ℝ) ^ (1 / Real.log N) ≤ 3 := by
    rw [Real.rpow_def_of_pos hNpos, show Real.log N * (1 / Real.log N) = 1 by field_simp]
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have hS := prs_summable a (show 1 < 1 + 1 / Real.log N by linarith)
  have hpt : ∀ n ∈ Finset.range (N + 1), residueClass a n / n ≤
      3 * (residueClass a n / (n : ℝ) ^ (1 + 1 / Real.log N)) := by
    intro n hn
    have hf := residueClass_nonneg a n
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hnN : (n : ℝ) ≤ N := by
      simp only [Finset.mem_range] at hn; exact_mod_cast Nat.lt_succ_iff.mp hn
    rw [Real.rpow_add hn0', Real.rpow_one]
    have ht : (n : ℝ) ^ (1 / Real.log N) ≤ 3 := (Real.rpow_le_rpow hn0'.le hnN hε.le).trans he
    have htp : 0 < (n : ℝ) ^ (1 / Real.log N) := Real.rpow_pos_of_pos hn0' _
    rw [mul_div_assoc', div_le_div_iff₀ hn0' (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hf hn0'.le) (sub_nonneg.mpr ht)]
  calc ∑ n ∈ Finset.range (N + 1), residueClass a n / (n : ℝ) ≤ ∑ n ∈ Finset.range (N + 1),
        3 * (residueClass a n / (n : ℝ) ^ (1 + 1 / Real.log N)) := Finset.sum_le_sum hpt
    _ = 3 * ∑ n ∈ Finset.range (N + 1),
        residueClass a n / (n : ℝ) ^ (1 + 1 / Real.log N) := by rw [Finset.mul_sum]
    _ ≤ 3 * ∑' n, residueClass a n / (n : ℝ) ^ (1 + 1 / Real.log N) := by
        gcongr
        exact hS.sum_le_tsum _ (fun n _ => by have := residueClass_nonneg a n; positivity)
    _ ≤ 3 * ((q.totient : ℝ)⁻¹ / (1 + 1 / Real.log N - 1) + C1) := by
        gcongr; exact hC1 ⟨by linarith, by linarith⟩
    _ = _ := by
        rw [show 1 + 1 / Real.log N - 1 = 1 / Real.log N by ring, div_div_eq_mul_div, div_one]
        ring

lemma prs_g_split (a : ZMod q) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), residueClass a n / (n : ℝ) =
      (∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a),
        Real.log p / p) +
      ∑ n ∈ Finset.range (N + 1), (if n.Prime then 0 else residueClass a n) / n := by
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime
  · by_cases hn : (n : ZMod q) = a
    · simp [hp, hn, residueClass, vonMangoldt_apply_prime hp]
    · simp [hp, hn, residueClass]
  · simp [hp]

lemma prs_h_bounds (a : ZMod q) : ∃ B : ℝ, ∀ N : ℕ,
    (∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a),
        Real.log p / p) ≤ ∑ n ∈ Finset.range (N + 1), residueClass a n / (n : ℝ) ∧
    (∑ n ∈ Finset.range (N + 1), residueClass a n / (n : ℝ)) - B ≤
      ∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a),
        Real.log p / p := by
  have hS := summable_residueClass_non_primes_div a
  have h0 : ∀ n : ℕ, 0 ≤ (if n.Prime then 0 else residueClass a n) / (n : ℝ) := by
    intro n
    have := residueClass_nonneg a n
    split_ifs <;> positivity
  refine ⟨∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / (n : ℝ), fun N => ?_⟩
  rw [prs_g_split]
  have h1 := hS.sum_le_tsum (Finset.range (N + 1)) (fun n _ => h0 n)
  have h2 := Finset.sum_nonneg (s := Finset.range (N + 1)) (fun n _ => h0 n)
  constructor <;> linarith

lemma prs_S_mono (a : ZMod q) {N N' : ℕ} (h : N ≤ N') :
    (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a) ⊆
      (Finset.range (N' + 1)).filter (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a) :=
  Finset.filter_subset_filter _ (Finset.range_subset_range.mpr (by omega))

lemma prs_P_mono (a : ZMod q) {N N' : ℕ} (h : N ≤ N') :
    ∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a),
        (1 : ℝ) / p ≤
      ∑ p ∈ (Finset.range (N' + 1)).filter (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a),
        (1 : ℝ) / p :=
  Finset.sum_le_sum_of_subset_of_nonneg (prs_S_mono a h) (fun _ _ _ => by positivity)

lemma prs_P_nonneg (a : ZMod q) (N : ℕ) :
    0 ≤ ∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a),
        (1 : ℝ) / p :=
  Finset.sum_nonneg (fun _ _ => by positivity)

lemma prs_incr (a : ZMod q) {N N' : ℕ} (hNN : N ≤ N') (hL : 0 < Real.log N') :
    (∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a),
        (1 : ℝ) / p) +
      ((∑ p ∈ (Finset.range (N' + 1)).filter (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a),
        Real.log p / p) -
       (∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a),
        Real.log p / p)) / Real.log N' ≤
      ∑ p ∈ (Finset.range (N' + 1)).filter (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a),
        (1 : ℝ) / p := by
  have key : ∑ p ∈ (Finset.range (N + 1)).filter
        (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a),
        ((1 : ℝ) / p - Real.log p / p / Real.log N') ≤
      ∑ p ∈ (Finset.range (N' + 1)).filter (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a),
        ((1 : ℝ) / p - Real.log p / p / Real.log N') := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (prs_S_mono a hNN)
    intro p hp _
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.2.1.one_lt.le
    have hpN : (p : ℝ) ≤ N' := by exact_mod_cast (by omega : p ≤ N')
    have hlog : Real.log p ≤ Real.log N' := Real.log_le_log (by linarith) hpN
    rw [sub_nonneg, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hlog (by linarith : (0 : ℝ) ≤ p)]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div] at key
  rw [sub_div]
  linarith

lemma prs_log_N (j : ℕ) : Real.log ((2 ^ (72 ^ j) : ℕ) : ℝ) = 72 ^ j * Real.log 2 := by
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  ring

lemma prs_main (ha : IsUnit a) : ∃ c : ℝ, 0 < c ∧ ∃ j0 : ℕ, ∀ m : ℕ,
    c * ((m : ℝ) - j0) ≤
      ∑ p ∈ (Finset.range (2 ^ (72 ^ m) + 1)).filter
        (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a), (1 : ℝ) / p := by
  obtain ⟨Cl, hCl⟩ := prs_g_lower (a := a) ha
  obtain ⟨Cu, hCu⟩ := prs_g_upper (a := a) ha
  obtain ⟨B, hB⟩ := prs_h_bounds a
  set φi : ℝ := (q.totient : ℝ)⁻¹ with hφi
  have hφ : 0 < φi := inv_pos.mpr (mod_cast (Nat.totient_pos.mpr q.pos_of_neZero))
  set D := Cl + B + Cu
  set K : ℝ := max 6 (48 * D / φi)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set j0 : ℕ := ⌈K / Real.log 2⌉₊
  have hK : ∀ j, j0 ≤ j → K ≤ Real.log ((2 ^ (72 ^ j) : ℕ) : ℝ) := by
    intro j hj
    rw [prs_log_N]
    have h1 : (j : ℝ) ≤ 72 ^ j := by exact_mod_cast (Nat.lt_pow_self (by norm_num)).le
    have h2 : K / Real.log 2 ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast hj)
    rw [div_le_iff₀ hl2] at h2
    nlinarith
  have hstep : ∀ j, j0 ≤ j →
      (∑ p ∈ (Finset.range (2 ^ (72 ^ j) + 1)).filter
        (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a), (1 : ℝ) / p) + φi / 48 ≤
      ∑ p ∈ (Finset.range (2 ^ (72 ^ (j + 1)) + 1)).filter
        (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a), (1 : ℝ) / p := by
    intro j hj
    have hKj := hK j hj
    have hKj1 := hK (j + 1) (by omega)
    have hK6 : 6 ≤ K := le_max_left _ _
    have hKD : 48 * D / φi ≤ K := le_max_right _ _
    have hL' : Real.log ((2 ^ (72 ^ (j + 1)) : ℕ) : ℝ) =
        72 * Real.log ((2 ^ (72 ^ j) : ℕ) : ℝ) := by
      rw [prs_log_N, prs_log_N, pow_succ]; ring
    have hle : 2 ^ (72 ^ j) ≤ 2 ^ (72 ^ (j + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hpos : 0 < Real.log ((2 ^ (72 ^ (j + 1)) : ℕ) : ℝ) := by linarith
    have hinc := prs_incr a hle hpos
    have hlo := hCl (2 ^ (72 ^ (j + 1))) (by linarith)
    have hup := hCu (2 ^ (72 ^ j)) (by linarith)
    have hb1 := (hB (2 ^ (72 ^ (j + 1)))).2
    have hb2 := (hB (2 ^ (72 ^ j))).1
    have hD : 48 * D ≤ Real.log ((2 ^ (72 ^ (j + 1)) : ℕ) : ℝ) * φi := by
      rw [div_le_iff₀ hφ] at hKD; nlinarith
    have : φi / 48 ≤ ((∑ p ∈ (Finset.range (2 ^ (72 ^ (j + 1)) + 1)).filter
          (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a), Real.log p / p) -
        (∑ p ∈ (Finset.range (2 ^ (72 ^ j) + 1)).filter
          (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a), Real.log p / p)) /
        Real.log ((2 ^ (72 ^ (j + 1)) : ℕ) : ℝ) := by
      rw [le_div_iff₀ hpos]
      rw [hL'] at hlo hD ⊢
      nlinarith
    linarith
  have hind : ∀ k : ℕ, φi / 48 * k ≤
      ∑ p ∈ (Finset.range (2 ^ (72 ^ (j0 + k)) + 1)).filter
        (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a), (1 : ℝ) / p := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, mul_zero]
      exact prs_P_nonneg a _
    | succ k ih =>
      have := hstep (j0 + k) (by omega)
      push_cast
      rw [← add_assoc]
      linarith
  refine ⟨φi / 48, by positivity, j0, fun m => ?_⟩
  rcases le_or_gt j0 m with h | h
  · have := hind (m - j0)
    rw [Nat.add_sub_cancel' h, Nat.cast_sub h] at this
    exact this
  · have : (m : ℝ) - j0 < 0 := by
      have : (m : ℝ) < j0 := by exact_mod_cast h
      linarith
    have := prs_P_nonneg a (2 ^ (72 ^ m))
    nlinarith

end prs

/-- Mertens-type lower bound for primes in an invertible residue class. -/
theorem prime_recip_sum_lower {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ᶠ z : ℕ in atTop,
      δ * Real.log (Real.log z) - C ≤
        ∑ p ∈ (Finset.range (z+1)).filter (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ZMod q) = a),
          (1 : ℝ) / p := by
  obtain ⟨c, hc, j0, hj⟩ := prs_main (a := a) ha
  have hl72 : 0 < Real.log 72 := Real.log_pos (by norm_num)
  refine ⟨c / Real.log 72, div_pos hc hl72, c * (1 + j0), ?_⟩
  filter_upwards [eventually_ge_atTop 3] with z hz
  have hz3 : (3 : ℝ) ≤ z := by exact_mod_cast hz
  have hlogz : 1 ≤ Real.log z := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have hll : 0 ≤ Real.log (Real.log z) := Real.log_nonneg hlogz
  set m := ⌊Real.log (Real.log z) / Real.log 72⌋₊
  have hm1 : (m : ℝ) ≤ Real.log (Real.log z) / Real.log 72 := Nat.floor_le (by positivity)
  have hm2 := Nat.lt_floor_add_one (Real.log (Real.log z) / Real.log 72)
  have h72 : (72 : ℝ) ^ m ≤ Real.log z := by
    rw [le_div_iff₀ hl72] at hm1
    calc (72 : ℝ) ^ m = Real.exp (m * Real.log 72) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
      _ ≤ Real.exp (Real.log (Real.log z)) := Real.exp_le_exp.mpr hm1
      _ = Real.log z := Real.exp_log (by linarith)
  have hNz : 2 ^ (72 ^ m) ≤ z := by
    have : ((2 ^ (72 ^ m) : ℕ) : ℝ) ≤ z := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      calc (2 : ℝ) ^ (72 ^ m) ≤ Real.exp 1 ^ (72 ^ m) := by
            gcongr; have := Real.add_one_le_exp 1; linarith
        _ = Real.exp ((72 ^ m : ℕ) : ℝ) := Real.exp_one_pow _
        _ ≤ Real.exp (Real.log z) := by
            apply Real.exp_le_exp.mpr; push_cast; exact h72
        _ = z := Real.exp_log (by linarith)
    exact_mod_cast this
  have hP := (hj m).trans (prs_P_mono a hNz)
  have : c * (Real.log (Real.log z) / Real.log 72 - 1 - j0) ≤ c * ((m : ℝ) - j0) := by
    gcongr; linarith
  calc c / Real.log 72 * Real.log (Real.log z) - c * (1 + j0)
      = c * (Real.log (Real.log z) / Real.log 72 - 1 - j0) := by ring
    _ ≤ _ := this.trans hP

end part_B

section part_C

open Finset

/-- Partial alternating binomial sums. -/
lemma brun_alt (j r : ℕ) :
    (∑ i ∈ range (r + 1), (-1 : ℝ) ^ i * ((j + 1).choose i : ℝ)) = (-1) ^ r * (j.choose r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

lemma brun_alt_ge (j r : ℕ) (hr : Even r) :
    (if j = 0 then (1 : ℝ) else 0) ≤ ∑ i ∈ range (r + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) := by
  rcases j with _ | j
  · simp [sum_range_succ', Nat.choose_zero_succ]
  · rw [brun_alt, hr.neg_one_pow]
    simp

lemma brun_bernoulli (s x : ℝ) (hs : 0 ≤ s) (hx : 0 ≤ x) (m : ℕ) :
    s ^ (m + 1) + (m + 1) * x * s ^ m ≤ (s + x) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 0 ≤ s ^ m := pow_nonneg hs m
    have h2 : 0 ≤ (m : ℝ) + 1 := by positivity
    rw [pow_succ (s + x) (m + 1)]
    push_cast
    have : (s ^ (m + 1) + (↑m + 1) * x * s ^ m) * (s + x) ≤ (s + x) ^ (m + 1) * (s + x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h3 : 0 ≤ (m + 1) * x * x * s ^ m := by positivity
    have e1 : s ^ (m + 1 + 1) = s ^ m * s * s := by ring
    have e2 : s ^ (m + 1) = s ^ m * s := by ring
    rw [e1, e2]
    rw [e2] at this
    nlinarith

section esymm
variable (x : ℕ → ℝ)

/-! In the lemmas below `e m Q` is the elementary symmetric sum
`∑ D ∈ Q.powersetCard m, ∏ p ∈ D, x p` and `t r Q` is its truncated alternating sum. -/

lemma brun_e_zero (e : ℕ → Finset ℕ → ℝ)
    (he : ∀ m Q, e m Q = ∑ D ∈ Q.powersetCard m, ∏ p ∈ D, x p) (Q : Finset ℕ) :
    e 0 Q = 1 := by simp [he]

lemma brun_e_empty (e : ℕ → Finset ℕ → ℝ)
    (he : ∀ m Q, e m Q = ∑ D ∈ Q.powersetCard m, ∏ p ∈ D, x p) (m : ℕ) :
    e (m + 1) ∅ = 0 := by
  rw [he, Finset.powersetCard_eq_empty.2 (by simp)]
  simp

lemma brun_e_insert (e : ℕ → Finset ℕ → ℝ)
    (he : ∀ m Q, e m Q = ∑ D ∈ Q.powersetCard m, ∏ p ∈ D, x p)
    (q : ℕ) (Q : Finset ℕ) (hq : q ∉ Q) (m : ℕ) :
    e (m + 1) (insert q Q) = e (m + 1) Q + x q * e m Q := by
  simp only [he]
  rw [powersetCard_succ_insert hq, sum_union, sum_image, mul_sum]
  · congr 1
    apply sum_congr rfl
    intro D hD
    rw [prod_insert]
    intro h
    exact hq ((mem_powersetCard.1 hD).1 h)
  · intro D hD D' hD' h
    have h1 : q ∉ D := fun h => hq ((mem_powersetCard.1 hD).1 h)
    have h2 : q ∉ D' := fun h => hq ((mem_powersetCard.1 hD').1 h)
    rw [← erase_insert h1, ← erase_insert h2]
    rw [h]
  · rw [disjoint_left]
    intro D hD hD'
    obtain ⟨D', -, rfl⟩ := mem_image.1 hD'
    exact hq ((mem_powersetCard.1 hD).1 (mem_insert_self _ _))

lemma brun_e_le (e : ℕ → Finset ℕ → ℝ)
    (he : ∀ m Q, e m Q = ∑ D ∈ Q.powersetCard m, ∏ p ∈ D, x p)
    (hx : ∀ p, 0 ≤ x p) (Q : Finset ℕ) (m : ℕ) :
    e m Q ≤ (∑ p ∈ Q, x p) ^ m / m.factorial := by
  induction Q using Finset.induction_on generalizing m with
  | empty =>
    rcases m with _ | m
    · simp [brun_e_zero x e he]
    · simp [brun_e_empty x e he]
  | insert q Q hq ih =>
    rcases m with _ | m
    · simp [brun_e_zero x e he]
    · rw [brun_e_insert x e he q Q hq, sum_insert hq]
      have hs : 0 ≤ ∑ p ∈ Q, x p := sum_nonneg (fun p _ => hx p)
      have hb := brun_bernoulli (∑ p ∈ Q, x p) (x q) hs (hx q) m
      have i1 := ih (m + 1)
      have i2 := ih m
      have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
      rw [Nat.factorial_succ]
      push_cast
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at i1
      rw [le_div_iff₀ hf] at i2
      rw [Nat.factorial_succ] at i1
      push_cast at i1
      rw [add_comm (x q)]
      have := mul_le_mul_of_nonneg_left i2 (hx q)
      nlinarith

lemma brun_B_zero (e : ℕ → Finset ℕ → ℝ)
    (he : ∀ m Q, e m Q = ∑ D ∈ Q.powersetCard m, ∏ p ∈ D, x p)
    (t : ℕ → Finset ℕ → ℝ) (ht : ∀ r Q, t r Q = ∑ i ∈ range (r + 1), (-1 : ℝ) ^ i * e i Q)
    (Q : Finset ℕ) : t 0 Q = 1 := by simp [ht, brun_e_zero x e he]

lemma brun_B_insert (e : ℕ → Finset ℕ → ℝ)
    (he : ∀ m Q, e m Q = ∑ D ∈ Q.powersetCard m, ∏ p ∈ D, x p)
    (t : ℕ → Finset ℕ → ℝ) (ht : ∀ r Q, t r Q = ∑ i ∈ range (r + 1), (-1 : ℝ) ^ i * e i Q)
    (q : ℕ) (Q : Finset ℕ) (hq : q ∉ Q) (r : ℕ) :
    t (r + 1) (insert q Q) = t (r + 1) Q - x q * t r Q := by
  simp only [ht]
  rw [sum_range_succ', sum_range_succ' _ (r + 1)]
  simp only [brun_e_insert x e he q Q hq, brun_e_zero x e he, mul_sum]
  rw [← sub_add_eq_add_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

lemma brun_B_bound (e : ℕ → Finset ℕ → ℝ)
    (he : ∀ m Q, e m Q = ∑ D ∈ Q.powersetCard m, ∏ p ∈ D, x p)
    (t : ℕ → Finset ℕ → ℝ) (ht : ∀ r Q, t r Q = ∑ i ∈ range (r + 1), (-1 : ℝ) ^ i * e i Q)
    (Q : Finset ℕ) (hx : ∀ p ∈ Q, 0 ≤ x p ∧ x p ≤ 1) (r : ℕ) :
    0 ≤ (-1 : ℝ) ^ r * (t r Q - ∏ p ∈ Q, (1 - x p)) ∧
      (-1 : ℝ) ^ r * (t r Q - ∏ p ∈ Q, (1 - x p)) ≤ e (r + 1) Q := by
  induction Q using Finset.induction_on generalizing r with
  | empty =>
    rcases r with _ | r
    · simp [brun_B_zero x e he t ht, brun_e_empty x e he]
    · simp only [ht, prod_empty]
      rw [sum_range_succ', brun_e_zero x e he, brun_e_empty x e he]
      have : ∀ i ∈ range (r + 1), (-1 : ℝ) ^ (i + 1) * e (i + 1) ∅ = 0 := by
        intro i _; rw [brun_e_empty x e he]; ring
      rw [sum_eq_zero this]
      simp
  | insert q Q hq ih =>
    have hxQ : ∀ p ∈ Q, 0 ≤ x p ∧ x p ≤ 1 := fun p hp => hx p (mem_insert_of_mem hp)
    have hxq := hx q (mem_insert_self q Q)
    have hP0 : 0 ≤ ∏ p ∈ Q, (1 - x p) := prod_nonneg (fun p hp => by linarith [hxQ p hp])
    have hP1 : ∏ p ∈ Q, (1 - x p) ≤ 1 :=
      prod_le_one (fun p hp => by linarith [hxQ p hp]) (fun p hp => by linarith [hxQ p hp])
    rw [prod_insert hq]
    rcases r with _ | r
    · have := (ih hxQ 0)
      simp only [brun_B_zero x e he t ht, pow_zero, one_mul, zero_add] at this ⊢
      rw [brun_e_insert x e he q Q hq, brun_e_zero x e he]
      constructor <;> nlinarith
    · rw [brun_B_insert x e he t ht q Q hq, brun_e_insert x e he q Q hq]
      have h1 := ih hxQ (r + 1)
      have h2 := ih hxQ r
      have e' : (-1 : ℝ) ^ (r + 1) * (t (r + 1) Q - x q * t r Q -
          (1 - x q) * ∏ p ∈ Q, (1 - x p)) = (-1 : ℝ) ^ (r + 1) * (t (r + 1) Q -
          ∏ p ∈ Q, (1 - x p)) + x q * ((-1 : ℝ) ^ r * (t r Q - ∏ p ∈ Q, (1 - x p))) := by
        ring
      rw [e']
      constructor
      · nlinarith
      · nlinarith
end esymm

lemma brun_modEq_prod (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) (a b : ℕ)
    (h : ∀ p ∈ D, a ≡ b [MOD p]) : a ≡ b [MOD ∏ p ∈ D, p] := by
  induction D using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert q D hq ih =>
    rw [prod_insert hq]
    have hcop : q.Coprime (∏ p ∈ D, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes (hD q (mem_insert_self _ _)) (hD p (mem_insert_of_mem hp))).2
        (fun h => hq (h ▸ hp))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1
      ⟨h q (mem_insert_self _ _), ih (fun p hp => hD p (mem_insert_of_mem hp))
        (fun p hp => h p (mem_insert_of_mem hp))⟩

lemma brun_crt (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) (E : ∀ p : ℕ, Finset (ZMod p)) :
    ((range (∏ p ∈ D, p)).filter (fun n => ∀ p ∈ D, (n : ZMod p) ∈ E p)).card
      = ∏ p ∈ D, (E p).card := by
  classical
  have : ∀ p : D, NeZero (p : ℕ) := fun p => ⟨(hD p p.2).ne_zero⟩
  set d := ∏ p ∈ D, p with hd
  let φ : ℕ → ((p : D) → ZMod (p : ℕ)) := fun n p => (n : ZMod (p : ℕ))
  have inj : Set.InjOn φ (range d) := by
    intro a ha b hb hab
    have h : ∀ p ∈ D, a ≡ b [MOD p] := by
      intro p hp
      have := congrFun hab ⟨p, hp⟩
      exact (ZMod.natCast_eq_natCast_iff a b p).1 this
    have := brun_modEq_prod D hD a b h
    rw [← hd] at this
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt (mem_range.1 ha), Nat.mod_eq_of_lt (mem_range.1 hb)] at this
  have himg : (range d).image φ = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn inj, card_range, Fintype.card_pi]
    simp only [ZMod.card]
    rw [hd, prod_coe_sort D (fun p => p)]
  have hfil : (range d).filter (fun n => ∀ p ∈ D, (n : ZMod p) ∈ E p) =
      (range d).filter (fun n => φ n ∈ Fintype.piFinset (fun p : D => E p)) := by
    apply filter_congr
    intro n _
    simp [φ, Fintype.mem_piFinset]
  have himg2 : (((range d).filter (fun n => φ n ∈ Fintype.piFinset (fun p : D => E p))).image φ)
      = Fintype.piFinset (fun p : D => E p) := by
    ext f
    constructor
    · rintro hf
      obtain ⟨n, hn, rfl⟩ := mem_image.1 hf
      exact (mem_filter.1 hn).2
    · intro hf
      have : f ∈ (range d).image φ := himg ▸ mem_univ f
      obtain ⟨n, hn, rfl⟩ := mem_image.1 this
      exact mem_image.2 ⟨n, mem_filter.2 ⟨hn, hf⟩, rfl⟩
  rw [hfil, ← card_image_of_injOn (inj.mono (filter_subset _ _)), himg2,
    Fintype.card_piFinset]
  exact prod_coe_sort D (fun p => (E p).card)

lemma brun_periodic (P : ℕ → Prop) [DecidablePred P] (d : ℕ) (hd : 0 < d)
    (hP : Function.Periodic P d) (M : ℕ) :
    |(Nat.count P M : ℝ) - M * Nat.count P d / d| ≤ Nat.count P d := by
  have hmul : ∀ q, Nat.count P (d * q) = q * Nat.count P d := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Nat.count_eq_card_filter_range, range_eq_Ico,
        ← Ico_union_Ico_eq_Ico (Nat.zero_le (d * q)) (Nat.le_add_right _ _), filter_union,
        card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
        Nat.filter_Ico_card_eq_of_periodic _ _ _ hP, ← range_eq_Ico,
        ← Nat.count_eq_card_filter_range, ih]
      ring
  set q := M / d
  have hlo : d * q ≤ M := Nat.mul_div_le M d
  have hhi : M < d * (q + 1) := by
    exact Nat.lt_mul_div_succ M hd
  have c1 := Nat.count_monotone P hlo
  have c2 := Nat.count_monotone P hhi.le
  rw [hmul] at c1 c2
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have r1 : (d : ℝ) * q ≤ M := by exact_mod_cast hlo
  have r2 : (M : ℝ) ≤ d * (q + 1) := by exact_mod_cast hhi.le
  have c1' : (q : ℝ) * Nat.count P d ≤ Nat.count P M := by exact_mod_cast c1
  have c2' : (Nat.count P M : ℝ) ≤ (q + 1) * Nat.count P d := by exact_mod_cast c2
  have hc : (0 : ℝ) ≤ Nat.count P d := Nat.cast_nonneg _
  have m1 : (q : ℝ) * Nat.count P d ≤ M * Nat.count P d / d := by
    rw [le_div_iff₀ hdR]; nlinarith
  have m2 : (M : ℝ) * Nat.count P d / d ≤ (q + 1) * Nat.count P d := by
    rw [div_le_iff₀ hdR]; nlinarith
  rw [abs_le]
  constructor <;> nlinarith

lemma brun_count_D (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) (k : ℕ)
    (E : ∀ p : ℕ, Finset (ZMod p)) (hE : ∀ p ∈ D, (E p).card = k) (N : ℕ) :
    |((∑ n ∈ range (N + 1), if (∀ p ∈ D, (n : ZMod p) ∈ E p) then (1 : ℝ) else 0) : ℝ)
      - (N + 1) * ∏ p ∈ D, ((k : ℝ) / p)| ≤ (k : ℝ) ^ D.card := by
  classical
  set d := ∏ p ∈ D, p with hd
  have hdpos : 0 < d := prod_pos (fun p hp => (hD p hp).pos)
  have hper : Function.Periodic (fun n : ℕ => ∀ p ∈ D, (n : ZMod p) ∈ E p) d := by
    intro n
    have : ∀ p ∈ D, ((d : ℕ) : ZMod p) = 0 := fun p hp =>
      (ZMod.natCast_eq_zero_iff d p).2 (dvd_prod_of_mem _ hp)
    simp only [Nat.cast_add]
    apply propext
    constructor
    · intro h p hp; have h' := h p hp; rwa [this p hp, add_zero] at h'
    · intro h p hp; rw [this p hp, add_zero]; exact h p hp
  have h1 := brun_periodic _ d hdpos hper (N + 1)
  have hc : Nat.count (fun n : ℕ => ∀ p ∈ D, (n : ZMod p) ∈ E p) d = k ^ D.card := by
    rw [Nat.count_eq_card_filter_range, hd, brun_crt D hD E, prod_congr rfl hE, prod_const]
  rw [hc, Nat.count_eq_card_filter_range] at h1
  rw [sum_boole]
  convert h1 using 3
  · rw [prod_div_distrib, prod_const, hd]
    push_cast
    ring
  · push_cast; rfl

lemma brun_bonf (Q : Finset ℕ) (E : ∀ p : ℕ, Finset (ZMod p)) (r : ℕ) (hr : Even r) (n : ℕ) :
    (if ∀ p ∈ Q, (n : ZMod p) ∉ E p then (1 : ℝ) else 0) ≤
      ∑ i ∈ range (r + 1), (-1 : ℝ) ^ i *
        ∑ D ∈ Q.powersetCard i, (if (∀ p ∈ D, (n : ZMod p) ∈ E p) then (1 : ℝ) else 0) := by
  classical
  set J := Q.filter (fun p => (n : ZMod p) ∈ E p) with hJ
  have hin : ∀ i, (∑ D ∈ Q.powersetCard i,
      (if (∀ p ∈ D, (n : ZMod p) ∈ E p) then (1 : ℝ) else 0)) = (J.card.choose i : ℝ) := by
    intro i
    rw [sum_boole, ← card_powersetCard]
    congr 2
    ext D
    simp only [mem_filter, mem_powersetCard, hJ, subset_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun p hp => ⟨h1 hp, h3 p hp⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun p hp => (h1 hp).1, h2⟩, fun p hp => (h1 hp).2⟩
  simp only [hin]
  have := brun_alt_ge J.card r hr
  convert this using 2
  rw [card_eq_zero, hJ, filter_eq_empty_iff]

lemma brun_err (n k r : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ range (r + 1), n.choose i * k ^ i ≤ ((n + 1) * k) ^ r := by
  calc ∑ i ∈ range (r + 1), n.choose i * k ^ i
      ≤ ∑ i ∈ range (r + 1), (n * k) ^ i * 1 ^ (r - i) * r.choose i := by
        apply sum_le_sum
        intro i hi
        have h1 : 1 ≤ r.choose i := Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hi))
        have h2 := Nat.choose_le_pow n i
        rw [one_pow, mul_one, mul_pow]
        calc n.choose i * k ^ i ≤ n ^ i * k ^ i := Nat.mul_le_mul_right _ h2
          _ = n ^ i * k ^ i * 1 := by ring
          _ ≤ n ^ i * k ^ i * r.choose i := Nat.mul_le_mul_left _ h1
    _ = (n * k + 1) ^ r := (add_pow _ _ _).symm
    _ ≤ ((n + 1) * k) ^ r := by
        apply Nat.pow_le_pow_left
        nlinarith

/-- Brun's pure sieve. -/
theorem brun_pure_sieve (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : ∀ p ∈ Q, k ≤ p)
    (E : ∀ p : ℕ, Finset (ZMod p)) (hE : ∀ p ∈ Q, (E p).card = k)
    (S : Set ℕ) (hS : ∀ s ∈ S, ∀ p ∈ Q, (s : ZMod p) ∉ E p)
    (r : ℕ) (hr : Even r) (N : ℕ) :
    ((S ∩ Set.Iic N).ncard : ℝ) ≤
      (N + 1) * (∏ p ∈ Q, (1 - (k : ℝ) / p)
        + (∑ p ∈ Q, (k : ℝ) / p) ^ (r + 1) / (r + 1).factorial)
      + (((Q.card + 1) * k : ℕ) : ℝ) ^ r := by
  classical
  set x : ℕ → ℝ := fun p => (k : ℝ) / p with hxdef
  obtain ⟨e, he⟩ : ∃ e : ℕ → Finset ℕ → ℝ,
      ∀ m Q, e m Q = ∑ D ∈ Q.powersetCard m, ∏ p ∈ D, x p := ⟨_, fun _ _ => rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → Finset ℕ → ℝ,
      ∀ r Q, t r Q = ∑ i ∈ range (r + 1), (-1 : ℝ) ^ i * e i Q := ⟨_, fun _ _ => rfl⟩
  have hx : ∀ p ∈ Q, 0 ≤ x p ∧ x p ≤ 1 := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hQ p hp).pos
    refine ⟨by positivity, ?_⟩
    rw [hxdef, div_le_one hp0]
    exact_mod_cast hk p hp
  -- step A
  have hA : ((S ∩ Set.Iic N).ncard : ℝ) ≤
      ∑ n ∈ range (N + 1), (if ∀ p ∈ Q, (n : ZMod p) ∉ E p then (1 : ℝ) else 0) := by
    rw [sum_boole]
    have hsub : S ∩ Set.Iic N ⊆
        ↑((range (N + 1)).filter (fun n => ∀ p ∈ Q, (n : ZMod p) ∉ E p)) := by
      intro s ⟨hs1, hs2⟩
      simp only [coe_filter, mem_range]
      exact ⟨Nat.lt_succ_of_le hs2, hS s hs1⟩
    have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  -- step B
  have hB := sum_le_sum (fun n (_ : n ∈ range (N + 1)) => brun_bonf Q E r hr n)
  -- step C
  have hC : (∑ n ∈ range (N + 1), ∑ i ∈ range (r + 1), (-1 : ℝ) ^ i *
        ∑ D ∈ Q.powersetCard i, (if (∀ p ∈ D, (n : ZMod p) ∈ E p) then (1 : ℝ) else 0)) =
      ∑ i ∈ range (r + 1), ∑ D ∈ Q.powersetCard i, (-1 : ℝ) ^ i *
        ∑ n ∈ range (N + 1), (if (∀ p ∈ D, (n : ZMod p) ∈ E p) then (1 : ℝ) else 0) := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  -- step D
  have hD : ∑ i ∈ range (r + 1), ∑ D ∈ Q.powersetCard i, (-1 : ℝ) ^ i *
        ∑ n ∈ range (N + 1), (if (∀ p ∈ D, (n : ZMod p) ∈ E p) then (1 : ℝ) else 0) ≤
      ∑ i ∈ range (r + 1), ∑ D ∈ Q.powersetCard i,
        ((N + 1) * ((-1 : ℝ) ^ i * ∏ p ∈ D, x p) + (k : ℝ) ^ i) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro D hDm
    obtain ⟨hDQ, hDc⟩ := mem_powersetCard.1 hDm
    have h := brun_count_D D (fun p hp => hQ p (hDQ hp)) k E (fun p hp => hE p (hDQ hp)) N
    rw [hDc] at h
    have h2 : (-1 : ℝ) ^ i * ((∑ n ∈ range (N + 1),
        (if (∀ p ∈ D, (n : ZMod p) ∈ E p) then (1 : ℝ) else 0)) - (N + 1) * ∏ p ∈ D, x p)
        ≤ (k : ℝ) ^ i := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact h
    linarith
  -- step D'
  have hD' : ∑ i ∈ range (r + 1), ∑ D ∈ Q.powersetCard i,
        ((N + 1) * ((-1 : ℝ) ^ i * ∏ p ∈ D, x p) + (k : ℝ) ^ i) =
      (N + 1) * t r Q + ((∑ i ∈ range (r + 1), Q.card.choose i * k ^ i : ℕ) : ℝ) := by
    rw [ht, mul_sum]
    push_cast
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [sum_add_distrib, sum_const, card_powersetCard, he, mul_sum, ← mul_sum]
    simp [nsmul_eq_mul]
  -- step E
  have hE1 := (brun_B_bound x e he t ht Q hx r).2
  rw [hr.neg_one_pow, one_mul] at hE1
  have hE2 := brun_e_le x e he (fun p => by positivity) Q (r + 1)
  -- step F
  have hF := brun_err Q.card k r hk1
  have hF' : ((∑ i ∈ range (r + 1), Q.card.choose i * k ^ i : ℕ) : ℝ) ≤
      (((Q.card + 1) * k : ℕ) : ℝ) ^ r := by exact_mod_cast hF
  have hN : (0 : ℝ) ≤ N + 1 := by positivity
  have hmain : t r Q ≤ ∏ p ∈ Q, (1 - x p) +
      (∑ p ∈ Q, x p) ^ (r + 1) / (r + 1).factorial := by linarith
  have := mul_le_mul_of_nonneg_left hmain hN
  calc ((S ∩ Set.Iic N).ncard : ℝ) ≤ (N + 1) * t r Q +
        ((∑ i ∈ range (r + 1), Q.card.choose i * k ^ i : ℕ) : ℝ) := by
          rw [← hD']; linarith
    _ ≤ _ := by simp only [hxdef] at this ⊢; linarith

end part_C

section part_F

open Filter Real

lemma sd_prod_le_exp (Q : Finset ℕ) (x : ℕ → ℝ) (h0 : ∀ p ∈ Q, x p ≤ 1) :
    ∏ p ∈ Q, (1 - x p) ≤ exp (- ∑ p ∈ Q, x p) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp; linarith [h0 p hp]
  · intro p _; linarith [Real.add_one_le_exp (-x p)]

lemma sd_sum_inv_le_log (Q : Finset ℕ) (z : ℕ) (hQ : Q ⊆ Finset.range (z + 1)) (h0 : 0 ∉ Q) :
    ∑ p ∈ Q, (1 : ℝ) / p ≤ 1 + Real.log z := by
  have hsub : Q ⊆ Finset.Icc 1 z := by
    intro p hp
    have := hQ hp
    simp only [Finset.mem_range] at this
    have : p ≠ 0 := fun h => h0 (h ▸ hp)
    simp only [Finset.mem_Icc]; omega
  calc ∑ p ∈ Q, (1 : ℝ) / p ≤ ∑ p ∈ Finset.Icc 1 z, (1 : ℝ) / p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (harmonic z : ℝ) := by
        rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
    _ ≤ 1 + Real.log z := harmonic_le_one_add_log z

lemma sd_trunc (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (hn : exp 2 * s ≤ n) :
    s ^ n / (n.factorial : ℝ) ≤ exp (-(n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hfac : (n : ℝ) ^ n / n.factorial ≤ exp n := Real.pow_div_factorial_le_exp _ hnr.le n
  have hfpos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hs' : s ≤ n * exp (-2) := by
    rw [Real.exp_neg]
    rw [le_mul_inv_iff₀ (exp_pos 2)]; linarith
  have h1 : s ^ n ≤ ((n : ℝ) * exp (-2)) ^ n := pow_le_pow_left₀ hs hs' n
  rw [mul_pow, ← Real.exp_nat_mul] at h1
  rw [div_le_iff₀ hfpos]
  have h2 : (n : ℝ) ^ n ≤ exp n * n.factorial := by rwa [div_le_iff₀ hfpos] at hfac
  calc s ^ n ≤ (n : ℝ) ^ n * exp (n * -2) := h1
    _ ≤ exp n * n.factorial * exp (n * -2) := by gcongr
    _ = exp (-(n : ℝ)) * n.factorial := by
        rw [mul_comm (exp (n:ℝ)), mul_assoc, ← Real.exp_add]
        rw [mul_comm]; congr 1; ring_nf

lemma sd_exp_neg_le (m : ℝ) (hm : 0 < m) :
    exp (-m) ≤ (Nat.factorial 402 : ℝ) / m ^ 402 := by
  have h := Real.pow_div_factorial_le_exp _ hm.le 402
  have hf : (0 : ℝ) < (Nat.factorial 402 : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [Real.exp_neg, le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ hf] at h
  calc (exp m)⁻¹ * m ^ 402 ≤ (exp m)⁻¹ * (exp m * (Nat.factorial 402 : ℝ)) := by gcongr
    _ = _ := by field_simp

lemma sd_log_le_sqrt : ∀ᶠ N : ℕ in atTop, Real.log N ^ 200 ≤ Real.sqrt N := by
  have h := (isLittleO_log_rpow_rpow_atTop (200 : ℝ) (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1)
  have h2 := tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop (0:ℝ)))
  filter_upwards [h2] with N ⟨hN, hN0⟩
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] at hN
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast]
  exact (le_abs_self _).trans hN

lemma sd_exp_two_lt : exp 2 < 7.4 := by
  have := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have h22 : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h22]; nlinarith

set_option maxHeartbeats 1000000 in
/-- The sieve step: a set missing, for every `k`, `k` classes modulo every large prime of an
invertible residue class has `≪ N / log^200 N` elements up to `N`. -/
theorem sieve_density {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) (S : Set ℕ)
    (hS : ∀ k : ℕ, ∃ p0 : ℕ, ∀ p : ℕ, p.Prime → p0 ≤ p → ((p : ℕ) : ZMod q) = a →
      ∃ E : Finset (ZMod p), E.card = k ∧ ∀ s ∈ S, ((s : ℕ) : ZMod p) ∉ E) :
    Asymptotics.IsBigO atTop (fun N : ℕ => ((S ∩ Set.Iic N).ncard : ℝ))
      (fun N : ℕ => (N : ℝ) / Real.log N ^ 200) := by
  classical
  obtain ⟨δ, hδ, C0, hB⟩ := prime_recip_sum_lower ha
  obtain ⟨Z0, hZ0⟩ := eventually_atTop.1 hB
  obtain ⟨k0, hk0⟩ := exists_nat_ge (402 / δ)
  set k := k0 + 1 with hkdef
  have hk1 : 1 ≤ k := by omega
  have hkδ : (402:ℝ) ≤ k * δ := by
    have : (402:ℝ) / δ ≤ k := by rw [hkdef]; push_cast; linarith
    rwa [div_le_iff₀ hδ] at this
  obtain ⟨p0, hp0⟩ := hS k
  set p1 := p0 + k with hp1
  let P : ℕ → Prop := fun p => p.Prime ∧ ((p : ℕ) : ZMod q) = a
  let good : ℕ → Prop := fun p => P p ∧ p1 ≤ p
  have hgood : ∀ p, good p → p.Prime ∧ p0 ≤ p ∧ ((p : ℕ) : ZMod q) = a := fun p h =>
    ⟨h.1.1, by omega, h.1.2⟩
  let E : ∀ p : ℕ, Finset (ZMod p) := fun p =>
    if h : good p then Classical.choose (hp0 p (hgood p h).1 (hgood p h).2.1 (hgood p h).2.2)
    else ∅
  have hE : ∀ p, good p → (E p).card = k ∧ ∀ s ∈ S, ((s : ℕ) : ZMod p) ∉ E p := by
    intro p h
    simp only [E, dif_pos h]
    exact Classical.choose_spec (hp0 p (hgood p h).1 (hgood p h).2.1 (hgood p h).2.2)
  set D := 80 * k * (k + 2) with hD
  have hDpos : 0 < D := by positivity
  set C1 := C0 + p1 with hC1
  set K2 : ℝ := exp (k * C1) * 2 ^ 402 + (Nat.factorial 402 : ℝ) with hK2
  have hK2pos : 0 < K2 := by positivity
  refine Asymptotics.IsBigO.of_bound (2 * K2 * (5 * D) ^ 201 + 1) ?_
  filter_upwards [sd_log_le_sqrt, eventually_ge_atTop (2 ^ (D * (Z0 + 2) ^ 2)),
    eventually_ge_atTop 3] with N hN1 hN2 hN3
  -- parameters
  set G := Nat.log 2 N with hG
  set m := Nat.sqrt (G / D) with hm
  have hGge : D * (Z0 + 2) ^ 2 ≤ G := Nat.le_log_of_pow_le (by norm_num) hN2
  have hmge : Z0 + 2 ≤ m := by
    rw [hm, Nat.le_sqrt, Nat.le_div_iff_mul_le hDpos]; nlinarith
  have hm1 : 1 ≤ m := by omega
  have hmm : m * m ≤ G / D := Nat.sqrt_le _
  have hmlt : G < (m + 1) * (m + 1) * D := by
    have := Nat.lt_succ_sqrt (G / D)
    rw [Nat.div_lt_iff_lt_mul hDpos] at this; simpa [hm] using this
  set z := 2 ^ m with hz
  have hzZ : Z0 ≤ z := by
    have := Nat.lt_two_pow_self (n := m); omega
  set Q := ((Finset.range (z + 1)).filter P).filter (fun p => p1 ≤ p) with hQ
  have hQmem : ∀ p ∈ Q, good p ∧ p ∈ Finset.range (z + 1) := by
    intro p hp
    simp only [hQ, Finset.mem_filter] at hp
    exact ⟨⟨hp.1.2, hp.2⟩, hp.1.1⟩
  have hQprime : ∀ p ∈ Q, p.Prime := fun p hp => (hQmem p hp).1.1.1
  have hQk : ∀ p ∈ Q, k ≤ p := fun p hp => by have := (hQmem p hp).1.2; omega
  have hsieve := brun_pure_sieve Q hQprime k hk1 hQk E (fun p hp => (hE p (hQmem p hp).1).1) S
    (fun s hs p hp => (hE p (hQmem p hp).1).2 s hs) (40 * k * m) ⟨20 * k * m, by ring⟩ N
  -- log z
  have hlogz : Real.log (z : ℝ) = m * Real.log 2 := by
    rw [hz]; push_cast; rw [Real.log_pow]
  have hlog2 : (1/2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  set L := (m : ℝ) * Real.log 2 with hL
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmR2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have hL1 : 1 ≤ L := by rw [hL]; nlinarith
  have hLm : (m : ℝ) / 2 ≤ L := by rw [hL]; nlinarith
  have hLm' : L ≤ m := by rw [hL]; nlinarith
  have hsum_eq : ∑ p ∈ Q, (k : ℝ) / p = k * ∑ p ∈ Q, (1 : ℝ) / p := by
    rw [Finset.mul_sum]; congr 1; ext p; ring
  -- lower bound on the prime sum over Q
  have hsumQ : δ * Real.log L - C1 ≤ ∑ p ∈ Q, (1 : ℝ) / p := by
    have h := hZ0 z hzZ
    rw [hlogz] at h
    have hsplit := Finset.sum_filter_add_sum_filter_not ((Finset.range (z + 1)).filter P)
      (fun p => p1 ≤ p) (fun p => (1 : ℝ) / p)
    have hsmall : ∑ p ∈ ((Finset.range (z + 1)).filter P).filter (fun p => ¬ p1 ≤ p),
        (1 : ℝ) / p ≤ p1 := by
      calc _ ≤ ∑ p ∈ ((Finset.range (z + 1)).filter P).filter (fun p => ¬ p1 ≤ p), (1 : ℝ) :=
            Finset.sum_le_sum fun p _ => by
              rcases Nat.eq_zero_or_pos p with h0 | h0
              · simp [h0]
              · rw [div_le_one (by exact_mod_cast h0)]; exact_mod_cast h0
        _ ≤ ∑ p ∈ Finset.range p1, (1 : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro p hp; simp only [Finset.mem_filter] at hp; simp only [Finset.mem_range]; omega
            · intro _ _ _; norm_num
        _ = p1 := by simp
    rw [hC1]
    linarith
  -- product term
  have hprod : ∏ p ∈ Q, (1 - (k : ℝ) / p) ≤ exp (k * C1) * 2 ^ 402 / (m : ℝ) ^ 402 := by
    have h1 := sd_prod_le_exp Q (fun p => (k : ℝ) / p) (fun p hp => by
      have := hQk p hp
      have hp0' : (0:ℝ) < p := by exact_mod_cast (hQprime p hp).pos
      rw [div_le_one hp0']; exact_mod_cast this)
    rw [hsum_eq] at h1
    have hLpos : 0 < L := by linarith
    have h3 : exp (-(k * ∑ p ∈ Q, (1 : ℝ) / p)) ≤ exp (k * C1) * exp (-(k * δ * Real.log L)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      have hk0' : (0:ℝ) ≤ k := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsumQ hk0']
    have h4 : exp (k * δ * Real.log L) = L ^ (k * δ) := by
      rw [Real.rpow_def_of_pos hLpos]; ring_nf
    have h5 : L ^ (402 : ℕ) ≤ L ^ (k * δ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by exact_mod_cast hkδ)
    have h6 : ((m : ℝ) / 2) ^ 402 ≤ L ^ 402 := pow_le_pow_left₀ (by positivity) hLm 402
    have hmpos : (0:ℝ) < m := by linarith
    calc ∏ p ∈ Q, (1 - (k : ℝ) / p) ≤ exp (k * C1) * exp (-(k * δ * Real.log L)) := h1.trans h3
      _ = exp (k * C1) / L ^ (k * δ) := by rw [Real.exp_neg, h4, div_eq_mul_inv]
      _ ≤ exp (k * C1) / ((m : ℝ) / 2) ^ 402 := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) (h6.trans h5)
      _ = exp (k * C1) * 2 ^ 402 / (m : ℝ) ^ 402 := by rw [div_pow]; field_simp
  -- truncation term
  have htrunc : (∑ p ∈ Q, (k : ℝ) / p) ^ (40 * k * m + 1) / ((40 * k * m + 1).factorial : ℝ)
      ≤ (Nat.factorial 402 : ℝ) / (m : ℝ) ^ 402 := by
    have hs0 : 0 ≤ ∑ p ∈ Q, (k : ℝ) / p := Finset.sum_nonneg fun _ _ => by positivity
    have hsle : ∑ p ∈ Q, (k : ℝ) / p ≤ k * (1 + L) := by
      have := sd_sum_inv_le_log Q z (fun p hp => (hQmem p hp).2)
        (fun h0 => Nat.not_prime_zero (hQprime 0 h0))
      rw [hlogz] at this
      rw [hsum_eq]; gcongr
    have he2 : exp 2 < 7.4 := sd_exp_two_lt
    have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk1
    have hn : exp 2 * (∑ p ∈ Q, (k : ℝ) / p) ≤ ((40 * k * m + 1 : ℕ) : ℝ) := by
      push_cast
      have h1 : ∑ p ∈ Q, (k : ℝ) / p ≤ k * (1 + m) := hsle.trans (by gcongr)
      have h2 : exp 2 * (∑ p ∈ Q, (k : ℝ) / p) ≤ 7.4 * (∑ p ∈ Q, (k : ℝ) / p) :=
        mul_le_mul_of_nonneg_right he2.le hs0
      have h3 : (k : ℝ) * 1 ≤ k * m := mul_le_mul_of_nonneg_left hmR (by positivity)
      linarith
    have := sd_trunc _ hs0 _ hn
    refine this.trans ?_
    refine (Real.exp_le_exp.2 (?_ : -(((40 * k * m + 1 : ℕ) : ℝ)) ≤ -(m : ℝ))).trans
      (sd_exp_neg_le m (by linarith))
    push_cast
    have h3 : (1 : ℝ) * m ≤ k * m := mul_le_mul_of_nonneg_right hkR (by positivity)
    linarith
  -- error term
  have herr : ((((Q.card + 1) * k : ℕ) : ℝ)) ^ (40 * k * m) ≤ Real.sqrt N := by
    set e := (m + 1 + k) * (40 * k * m) with he
    have hcard : Q.card ≤ z + 1 := by
      calc Q.card ≤ ((Finset.range (z + 1)).filter P).card := Finset.card_filter_le _ _
        _ ≤ (Finset.range (z + 1)).card := Finset.card_filter_le _ _
        _ = z + 1 := Finset.card_range _
    have h1 : (Q.card + 1) * k ≤ 2 ^ (m + 1 + k) := by
      have h2m : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
      have hz2 : z + 2 ≤ 2 ^ (m + 1) := by
        rw [hz, pow_succ]; omega
      have hk2 : k ≤ 2 ^ k := (Nat.lt_two_pow_self).le
      calc (Q.card + 1) * k ≤ 2 ^ (m + 1) * 2 ^ k := Nat.mul_le_mul (by omega) hk2
        _ = 2 ^ (m + 1 + k) := by rw [← pow_add]
    have h2 : ((Q.card + 1) * k) ^ (40 * k * m) ≤ 2 ^ e := by
      calc _ ≤ (2 ^ (m + 1 + k)) ^ (40 * k * m) := Nat.pow_le_pow_left h1 _
        _ = 2 ^ e := by rw [← pow_mul]
    have h3 : 2 * e ≤ G := by
      have hmk : m + 1 + k ≤ (k + 2) * m := by nlinarith
      calc 2 * e = 2 * ((m + 1 + k) * (40 * k * m)) := rfl
        _ ≤ 2 * (((k + 2) * m) * (40 * k * m)) := by gcongr
        _ = D * (m * m) := by rw [hD]; ring
        _ ≤ D * (G / D) := Nat.mul_le_mul_left _ hmm
        _ ≤ G := Nat.mul_div_le G D
    have h4 : (2 ^ e) ^ 2 ≤ N := by
      calc (2 ^ e) ^ 2 = 2 ^ (2 * e) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ G := Nat.pow_le_pow_right (by norm_num) h3
        _ ≤ N := Nat.pow_log_le_self 2 (by omega)
    have h5 : ((((Q.card + 1) * k : ℕ) : ℝ)) ^ (40 * k * m) ≤ ((2 ^ e : ℕ) : ℝ) := by
      exact_mod_cast h2
    refine h5.trans (Real.le_sqrt_of_sq_le ?_)
    exact_mod_cast h4
  -- log N vs m
  have hlogN : Real.log N ≤ 5 * D * (m : ℝ) ^ 2 := by
    have h1 : N < 2 ^ (G + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h2 : Real.log N < ((G : ℝ) + 1) * Real.log 2 := by
      have := Real.log_lt_log hNpos (show (N : ℝ) < (2 : ℝ) ^ (G + 1) by exact_mod_cast h1)
      rw [Real.log_pow] at this; push_cast at this; exact this
    have h3 : (G : ℝ) + 1 ≤ 4 * D * (m : ℝ) ^ 2 := by
      have : G + 1 ≤ 4 * D * m ^ 2 := by nlinarith
      exact_mod_cast this
    have hD1 : (1:ℝ) ≤ D := by exact_mod_cast hDpos
    have hG0 : (0:ℝ) ≤ G := by positivity
    nlinarith
  have hlogN1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have : (3:ℝ) ≤ N := by exact_mod_cast hN3
    linarith
  have hmpow : (Real.log N / (5 * D)) ^ 201 ≤ (m : ℝ) ^ 402 := by
    rw [show (402 : ℕ) = 2 * 201 by norm_num, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (by positivity)]; linarith
  -- combine
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hmain : ((S ∩ Set.Iic N).ncard : ℝ) ≤ (N + 1) * (K2 / (m : ℝ) ^ 402) + Real.sqrt N := by
    refine hsieve.trans ?_
    have : ∏ p ∈ Q, (1 - (k : ℝ) / p) + (∑ p ∈ Q, (k : ℝ) / p) ^ (40 * k * m + 1) /
        ((40 * k * m + 1).factorial : ℝ) ≤ K2 / (m : ℝ) ^ 402 := by
      rw [hK2, add_div]; exact add_le_add hprod htrunc
    have hN1' : (0:ℝ) ≤ N + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hN1']
  have hlp : 0 < Real.log N := by linarith
  have hb1 : (N + 1 : ℝ) * (K2 / (m : ℝ) ^ 402) ≤
      2 * K2 * (5 * D) ^ 201 * (N / Real.log N ^ 200) := by
    have hq1 : K2 / (m : ℝ) ^ 402 ≤ K2 / (Real.log N / (5 * D)) ^ 201 :=
      div_le_div_of_nonneg_left hK2pos.le (by positivity) hmpow
    have hq2 : K2 / (Real.log N / (5 * D)) ^ 201 = K2 * (5 * D) ^ 201 / Real.log N ^ 201 := by
      rw [div_pow]; field_simp
    have hq3 : Real.log N ^ 200 ≤ Real.log N ^ 201 := pow_le_pow_right₀ hlogN1 (by norm_num)
    have hq4 : K2 * (5 * D) ^ 201 / Real.log N ^ 201 ≤ K2 * (5 * D) ^ 201 / Real.log N ^ 200 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hq3
    have hN1 : (N + 1 : ℝ) ≤ 2 * N := by
      have : (3:ℝ) ≤ N := by exact_mod_cast hN3
      linarith
    calc (N + 1 : ℝ) * (K2 / (m : ℝ) ^ 402)
        ≤ (2 * N) * (K2 * (5 * D) ^ 201 / Real.log N ^ 200) := by
          apply mul_le_mul hN1 (hq1.trans (hq2.le.trans hq4)) (by positivity) (by positivity)
      _ = _ := by ring
  have hb2 : Real.sqrt N ≤ N / Real.log N ^ 200 := by
    rw [le_div_iff₀ (by positivity)]
    calc Real.sqrt N * Real.log N ^ 200 ≤ Real.sqrt N * Real.sqrt N := by gcongr
      _ = N := Real.mul_self_sqrt hNR.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  nlinarith

end part_F

section part_E

open Filter

/-- fibres of `x ↦ d * x ^ 2` on a field have at most two elements -/
lemma tc_card_le_two_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F] (d : F) (hd : d ≠ 0)
    (U : Finset F) : U.card ≤ 2 * (U.image (fun x => d * x ^ 2)).card := by
  apply Finset.card_le_mul_card_image
  intro b _
  by_cases h : ∃ x ∈ U, d * x ^ 2 = b
  · obtain ⟨x, _, hx⟩ := h
    calc (U.filter fun y => d * y ^ 2 = b).card ≤ ({x, -x} : Finset F).card := by
          apply Finset.card_le_card
          intro y hy
          simp only [Finset.mem_filter] at hy
          have : y ^ 2 = x ^ 2 := by
            have := hy.2.trans hx.symm
            exact mul_left_cancel₀ hd this
          rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h1 | h1 <;> simp [h1]
      _ ≤ 2 := Finset.card_le_two
  · push Not at h
    have : (U.filter fun y => d * y ^ 2 = b) = ∅ := by
      ext y; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact h y
    rw [this]; simp

open Classical in
/-- The image count at a prime where `c` is a non-residue: `|S mod p| + |T mod p| ≤ p + 3`. -/
lemma tc_key (c : ℕ) (A S T : Set ℕ) (hS : ∀ s ∈ S, s ^ 2 ∈ A) (hT : ∀ t ∈ T, c * t ^ 2 ∈ A)
    (p : ℕ) [Fact p.Prime] (hc : ¬ IsSquare ((c : ZMod p)))
    (hA : Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) :
    (Finset.univ.filter (fun u : ZMod p => ∃ s ∈ S, (s : ZMod p) = u)).card +
      (Finset.univ.filter (fun u : ZMod p => ∃ t ∈ T, (t : ZMod p) = u)).card ≤ p + 3 := by
  classical
  set U := Finset.univ.filter (fun u : ZMod p => ∃ s ∈ S, (s : ZMod p) = u)
  set V := Finset.univ.filter (fun u : ZMod p => ∃ t ∈ T, (t : ZMod p) = u)
  have hc0 : (c : ZMod p) ≠ 0 := fun h => hc (h ▸ ⟨0, by simp⟩)
  have hU := tc_card_le_two_mul (1 : ZMod p) one_ne_zero U
  have hV := tc_card_le_two_mul (c : ZMod p) hc0 V
  set SQ := U.image (fun x => (1 : ZMod p) * x ^ 2)
  set CT := V.image (fun x => (c : ZMod p) * x ^ 2)
  have hsub : ((SQ ∪ CT : Finset (ZMod p)) : Set (ZMod p)) ⊆
      Set.image (fun a : ℕ => (a : ZMod p)) A := by
    intro w hw
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, SQ, CT, Finset.mem_image, U, V,
      Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨x, ⟨s, hs, rfl⟩, rfl⟩ | ⟨x, ⟨t, ht, rfl⟩, rfl⟩
    · exact ⟨s ^ 2, hS s hs, by push_cast; ring⟩
    · exact ⟨c * t ^ 2, hT t ht, by push_cast; ring⟩
  have hinter : (SQ ∩ CT).card ≤ 1 := by
    calc (SQ ∩ CT).card ≤ ({0} : Finset (ZMod p)).card := by
          apply Finset.card_le_card
          intro w hw
          simp only [Finset.mem_inter, SQ, CT, Finset.mem_image] at hw
          obtain ⟨⟨x, _, rfl⟩, ⟨y, _, hy⟩⟩ := hw
          simp only [Finset.mem_singleton]
          by_cases hy0 : y = 0
          · subst hy0; simp at hy; simp [← hy]
          · exfalso; apply hc
            refine ⟨x / y, ?_⟩
            field_simp
            linear_combination hy
      _ = 1 := by simp
  have hcardU : (SQ ∪ CT).card ≤ (p + 1) / 2 := by
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at this
    exact this.trans hA
  have := Finset.card_union_add_card_inter SQ CT
  omega

/-- If `T` is infinite, then at all large non-residue primes `S` misses `k` classes. -/
lemma tc_avoid (c : ℕ) (A S T : Set ℕ) (hS : ∀ s ∈ S, s ^ 2 ∈ A) (hT : ∀ t ∈ T, c * t ^ 2 ∈ A)
    (hTinf : T.Infinite) (P0 : ℕ)
    (hres : ∀ p ≥ P0, Nat.Prime p →
      Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) (k : ℕ) :
    ∃ p0 : ℕ, ∀ p : ℕ, p.Prime → p0 ≤ p → ¬ IsSquare ((c : ZMod p)) →
      ∃ E : Finset (ZMod p), E.card = k ∧ ∀ s ∈ S, ((s : ℕ) : ZMod p) ∉ E := by
  classical
  obtain ⟨F, hFT, hFc⟩ := hTinf.exists_subset_card_eq (k + 3)
  refine ⟨P0 + F.sup id + 1, fun p hp hp0 hc => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hkey := tc_key c A S T hS hT p hc (hres p (by omega) hp)
  set U := Finset.univ.filter (fun u : ZMod p => ∃ s ∈ S, (s : ZMod p) = u)
  set V := Finset.univ.filter (fun u : ZMod p => ∃ t ∈ T, (t : ZMod p) = u)
  have hV : k + 3 ≤ V.card := by
    have hinj : Set.InjOn (fun t : ℕ => (t : ZMod p)) (F : Set ℕ) := by
      intro x hx y hy hxy
      have hxl : x < p := by
        have := Finset.le_sup (f := id) hx; simp at this; omega
      have hyl : y < p := by
        have := Finset.le_sup (f := id) hy; simp at this; omega
      simp only at hxy
      rw [ZMod.natCast_eq_natCast_iff'] at hxy
      rwa [Nat.mod_eq_of_lt hxl, Nat.mod_eq_of_lt hyl] at hxy
    calc k + 3 = (F.image (fun t : ℕ => (t : ZMod p))).card := by
          rw [Finset.card_image_of_injOn hinj, hFc]
      _ ≤ V.card := by
          apply Finset.card_le_card
          intro u hu
          simp only [Finset.mem_image] at hu
          obtain ⟨t, ht, rfl⟩ := hu
          simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨t, hFT ht, rfl⟩
  have hUc : k ≤ Uᶜ.card := by
    rw [Finset.card_compl, ZMod.card]; omega
  obtain ⟨E, hEsub, hEc⟩ := Finset.exists_subset_card_eq hUc
  refine ⟨E, hEc, fun s hs hsE => ?_⟩
  have := hEsub hsE
  simp only [Finset.mem_compl, U, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
    not_and] at this
  exact this s hs rfl

lemma tc_sqrt_tendsto : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨b * b, fun n hn => Nat.le_sqrt.2 hn⟩

lemma tc_rescale : Asymptotics.IsBigO atTop
    (fun X : ℕ => ((Nat.sqrt X : ℕ) : ℝ) / Real.log (Nat.sqrt X : ℕ) ^ 200)
    (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100) := by
  refine Asymptotics.IsBigO.of_bound (4 ^ 200) ?_
  filter_upwards [eventually_ge_atTop (2 ^ 16)] with X hX
  set n := Nat.sqrt X with hn
  have hXR : (2:ℝ) ^ 16 ≤ X := by exact_mod_cast hX
  have hXpos : (0:ℝ) < X := by linarith [pow_pos (by norm_num : (0:ℝ) < 2) 16]
  have hsq : Real.sqrt X ≤ n + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have := Nat.lt_succ_sqrt X
    have : (X : ℝ) < (n + 1) * (n + 1) := by exact_mod_cast this
    nlinarith
  have hsq2 : (n : ℝ) ≤ Real.sqrt X := by
    rw [Real.le_sqrt (by positivity) hXpos.le]
    exact_mod_cast Nat.sqrt_le' X
  have hs256 : (256 : ℝ) ≤ Real.sqrt X := by
    rw [Real.le_sqrt (by norm_num) hXpos.le]; norm_num at hXR ⊢; linarith
  have hn2 : Real.sqrt X / 2 ≤ n := by linarith
  have hnpos : (0:ℝ) < n := by linarith
  have hlogX : 16 * Real.log 2 ≤ Real.log X := by
    have := Real.log_le_log (by positivity) hXR
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlogX1 : 1 ≤ Real.log X := by linarith
  have hlogn : Real.log X / 4 ≤ Real.log n := by
    have h1 : Real.log (Real.sqrt X / 2) ≤ Real.log n := Real.log_le_log (by positivity) hn2
    rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hXpos.le] at h1
    linarith
  have hlogn0 : 0 < Real.log n := by linarith
  have hp1 : (Real.log X) ^ 100 / 4 ^ 200 ≤ Real.log n ^ 200 := by
    calc (Real.log X) ^ 100 / 4 ^ 200 ≤ (Real.log X) ^ 200 / 4 ^ 200 := by
          exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hlogX1 (by norm_num)) (by positivity)
      _ = (Real.log X / 4) ^ 200 := by rw [div_pow]
      _ ≤ Real.log n ^ 200 := by gcongr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  calc (n : ℝ) / Real.log n ^ 200 ≤ Real.sqrt X / ((Real.log X) ^ 100 / 4 ^ 200) := by
        apply div_le_div₀ (by positivity) hsq2 (by positivity) hp1
    _ = 4 ^ 200 * (Real.sqrt X / Real.log X ^ 100) := by field_simp

lemma tc_count (c : ℕ) (hc1 : 1 ≤ c) (A S T : Set ℕ)
    (hS : S = {x | x ^ 2 ∈ A}) (hT : T = {y | c * y ^ 2 ∈ A})
    (hA : A ⊆ {n | ∃ x, n = x ^ 2} ∪ {n | ∃ y, n = c * y ^ 2}) (X : ℕ) :
    ((A ∩ Set.Iic X).ncard : ℝ) ≤
      ((S ∩ Set.Iic (Nat.sqrt X)).ncard : ℝ) + ((T ∩ Set.Iic (Nat.sqrt X)).ncard : ℝ) := by
  have hsub : A ∩ Set.Iic X ⊆ (fun x => x ^ 2) '' (S ∩ Set.Iic (Nat.sqrt X)) ∪
      (fun y => c * y ^ 2) '' (T ∩ Set.Iic (Nat.sqrt X)) := by
    rintro n ⟨hnA, hnX⟩
    simp only [Set.mem_Iic] at hnX
    rcases hA hnA with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · left
      refine ⟨x, ⟨by rw [hS]; exact hnA, ?_⟩, rfl⟩
      simp only [Set.mem_Iic]; rw [Nat.le_sqrt]; nlinarith
    · right
      refine ⟨y, ⟨by rw [hT]; exact hnA, ?_⟩, rfl⟩
      simp only [Set.mem_Iic]; rw [Nat.le_sqrt]; nlinarith
  have hfS : (S ∩ Set.Iic (Nat.sqrt X)).Finite := (Set.finite_Iic _).inter_of_right _
  have hfT : (T ∩ Set.Iic (Nat.sqrt X)).Finite := (Set.finite_Iic _).inter_of_right _
  have h1 := Set.ncard_le_ncard hsub ((hfS.image _).union (hfT.image _))
  have h2 := Set.ncard_union_le ((fun x => x ^ 2) '' (S ∩ Set.Iic (Nat.sqrt X)))
      ((fun y => c * y ^ 2) '' (T ∩ Set.Iic (Nat.sqrt X)))
  have h3 := Set.ncard_image_le (f := fun x => x ^ 2) hfS
  have h4 := Set.ncard_image_le (f := fun y => c * y ^ 2) hfT
  exact_mod_cast h1.trans (h2.trans (Nat.add_le_add h3 h4))

/-- **NL3.** The finite-exception form of Green's Problem 47 holds for every set contained in
two square cosets `{x^2} ∪ {c*y^2}` with `c` not a perfect square. -/
theorem finite_exceptions_two_cosets :
    ∀ (c : ℕ), ¬ IsSquare c → ∀ A : Set ℕ,
      A ⊆ {n | ∃ x, n = x ^ 2} ∪ {n | ∃ y, n = c * y ^ 2} →
      (∀ᶠ p in atTop, Nat.Prime p →
        Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
      ((fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪
        (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100))
      ∨ (∃ P : Polynomial ℚ, P.degree = 2 ∧
          {a ∈ A | ¬∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite) := by
  intro c hc A hA hres
  have hc0 : c ≠ 0 := by rintro rfl; exact hc ⟨0, rfl⟩
  set S : Set ℕ := {x | x ^ 2 ∈ A} with hSdef
  set T : Set ℕ := {y | c * y ^ 2 ∈ A} with hTdef
  by_cases hTf : T.Finite
  · right
    refine ⟨Polynomial.X ^ 2, by simp, ?_⟩
    apply (hTf.image (fun y => c * y ^ 2)).subset
    rintro n ⟨hnA, hn⟩
    rcases hA hnA with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact absurd ⟨(x : ℤ), by simp⟩ hn
    · exact ⟨y, hnA, rfl⟩
  by_cases hSf : S.Finite
  · right
    refine ⟨Polynomial.C (c : ℚ) * Polynomial.X ^ 2, ?_, ?_⟩
    · rw [Polynomial.degree_C_mul (by exact_mod_cast hc0)]; simp
    apply (hSf.image (fun x => x ^ 2)).subset
    rintro n ⟨hnA, hn⟩
    rcases hA hnA with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨x, hnA, rfl⟩
    · exact absurd ⟨(y : ℤ), by simp⟩ hn
  left
  obtain ⟨q, hq, a, ha, hqa⟩ := exists_nonresidue_class c hc
  haveI : NeZero q := ⟨hq⟩
  obtain ⟨P0, hP0⟩ := eventually_atTop.1 hres
  have hres' : ∀ p ≥ P0, Nat.Prime p →
      Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2 := hP0
  have hSm : ∀ s ∈ S, s ^ 2 ∈ A := fun s hs => hs
  have hTm : ∀ t ∈ T, c * t ^ 2 ∈ A := fun t ht => ht
  -- sieve for S (uses T infinite)
  have hSsieve := sieve_density ha S (fun k => by
    obtain ⟨p0, hp0⟩ := tc_avoid c A S T hSm hTm hTf P0 hres' k
    exact ⟨p0, fun p hp hpp hpa => hp0 p hp hpp (hqa p hp hpa)⟩)
  -- sieve for T (uses S infinite)
  have hTsieve := sieve_density ha T (fun k => by
    obtain ⟨F, hFS, hFc⟩ := (show S.Infinite from hSf).exists_subset_card_eq (k + 3)
    classical
    refine ⟨P0 + F.sup id + 1, fun p hp hp0 hpa => ?_⟩
    haveI : Fact p.Prime := ⟨hp⟩
    have hcp := hqa p hp hpa
    have hkey := tc_key c A S T hSm hTm p hcp (hres' p (by omega) hp)
    set U := Finset.univ.filter (fun u : ZMod p => ∃ s ∈ S, (s : ZMod p) = u)
    set V := Finset.univ.filter (fun u : ZMod p => ∃ t ∈ T, (t : ZMod p) = u)
    have hU : k + 3 ≤ U.card := by
      have hinj : Set.InjOn (fun t : ℕ => (t : ZMod p)) (F : Set ℕ) := by
        intro x hx y hy hxy
        have hxl : x < p := by
          have := Finset.le_sup (f := id) hx; simp at this; omega
        have hyl : y < p := by
          have := Finset.le_sup (f := id) hy; simp at this; omega
        simp only at hxy
        rw [ZMod.natCast_eq_natCast_iff'] at hxy
        rwa [Nat.mod_eq_of_lt hxl, Nat.mod_eq_of_lt hyl] at hxy
      calc k + 3 = (F.image (fun t : ℕ => (t : ZMod p))).card := by
            rw [Finset.card_image_of_injOn hinj, hFc]
        _ ≤ U.card := by
            apply Finset.card_le_card
            intro u hu
            simp only [Finset.mem_image] at hu
            obtain ⟨t, ht, rfl⟩ := hu
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨t, hFS ht, rfl⟩
    have hVc : k ≤ Vᶜ.card := by
      rw [Finset.card_compl, ZMod.card]; omega
    obtain ⟨E, hEsub, hEc⟩ := Finset.exists_subset_card_eq hVc
    refine ⟨E, hEc, fun s hs hsE => ?_⟩
    have := hEsub hsE
    simp only [Finset.mem_compl, V, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and] at this
    exact this s hs rfl)
  have hsum := ((hSsieve.comp_tendsto tc_sqrt_tendsto).add
    (hTsieve.comp_tendsto tc_sqrt_tendsto)).trans tc_rescale
  refine Asymptotics.IsBigO.trans ?_ hsum
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun X => ?_)
  have h := tc_count c (Nat.one_le_iff_ne_zero.2 hc0) A S T hSdef hTdef hA X
  simp only [Function.comp_apply, one_mul, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact h

end part_E

section transfer

open Filter

/-- The residue hypothesis passes to any set all of whose elements are affine images
`m*a + b` of elements of `A`. -/
lemma adm_affine (A : Set ℕ) (m : ℕ) (b : ℤ)
    (hA : ∀ᶠ p in atTop, Nat.Prime p →
      Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2)
    (B : Set ℕ) (hB : ∀ n ∈ B, ∃ a ∈ A, (n : ℤ) = m * a + b) :
    ∀ᶠ p in atTop, Nat.Prime p →
      Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) B) ≤ (p + 1) / 2 := by
  filter_upwards [hA] with p hp hpp
  haveI : NeZero p := ⟨hpp.ne_zero⟩
  refine le_trans ?_ (hp hpp)
  have hsub : Set.image (fun a : ℕ => (a : ZMod p)) B ⊆
      (fun u : ZMod p => (m : ZMod p) * u + (b : ZMod p)) ''
        Set.image (fun a : ℕ => (a : ZMod p)) A := by
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨a, ha, hna⟩ := hB n hn
    refine ⟨(a : ZMod p), ⟨a, ha, rfl⟩, ?_⟩
    have := congrArg (fun z : ℤ => (z : ZMod p)) hna
    push_cast at this
    exact this.symm
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

/-- The sparse disjunct pulls back along `a ↦ m*a + b` up to finitely many exceptions. -/
lemma sparse_back (A B : Set ℕ) (m : ℕ) (hm : 0 < m) (b : ℤ)
    (hAB : {a ∈ A | ∀ n ∈ B, (n : ℤ) ≠ m * a + b}.Finite)
    (hB : (fun X : ℕ => ((B ∩ Set.Iic X).ncard : ℝ)) ≪
        (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100)) :
    (fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪
        (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100) := by
  set F := {a ∈ A | ∀ n ∈ B, (n : ℤ) ≠ m * a + b} with hFdef
  set K : ℕ := b.toNat with hK
  have hbK : b ≤ (K : ℤ) := Int.self_le_toNat b
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hφ : Tendsto (fun X : ℕ => m * X + K) atTop atTop :=
    tendsto_atTop_mono (fun X => le_add_right (Nat.le_mul_of_pos_left X hm)) tendsto_id
  -- pointwise count
  have hcount : ∀ X : ℕ, ((A ∩ Set.Iic X).ncard : ℝ) ≤
      (F.ncard : ℝ) + ((B ∩ Set.Iic (m * X + K)).ncard : ℝ) := by
    intro X
    have hsub : A ∩ Set.Iic X ⊆ F ∪ ((A ∩ Set.Iic X) \ F) := by
      intro a ha
      by_cases h : a ∈ F
      · exact Or.inl h
      · exact Or.inr ⟨ha, h⟩
    have hfinD : ((A ∩ Set.Iic X) \ F).Finite :=
      ((Set.finite_Iic X).inter_of_right A).subset Set.sdiff_subset
    have h1 := Set.ncard_le_ncard hsub (hAB.union hfinD)
    have h2 := Set.ncard_union_le F ((A ∩ Set.Iic X) \ F)
    have h3 : ((A ∩ Set.Iic X) \ F).ncard ≤ (B ∩ Set.Iic (m * X + K)).ncard := by
      apply Set.ncard_le_ncard_of_injOn (fun a : ℕ => ((m : ℤ) * a + b).toNat)
      · rintro a ⟨⟨haA, haX⟩, haF⟩
        have : ¬ (∀ n ∈ B, (n : ℤ) ≠ m * a + b) := fun h => haF ⟨haA, h⟩
        push Not at this
        obtain ⟨n, hnB, hn⟩ := this
        have hnat : ((m : ℤ) * a + b).toNat = n := by rw [← hn]; simp
        rw [hnat]
        refine ⟨hnB, ?_⟩
        simp only [Set.mem_Iic] at haX ⊢
        have : (n : ℤ) ≤ (m * X + K : ℕ) := by
          rw [hn]; push_cast
          have : (m : ℤ) * a ≤ m * X := by
            apply mul_le_mul_of_nonneg_left (by exact_mod_cast haX) (by positivity)
          linarith
        exact_mod_cast this
      · rintro a ⟨⟨haA, -⟩, haF⟩ a' ⟨⟨haA', -⟩, haF'⟩ hEq
        have e1 : ¬ (∀ n ∈ B, (n : ℤ) ≠ m * a + b) := fun h => haF ⟨haA, h⟩
        have e2 : ¬ (∀ n ∈ B, (n : ℤ) ≠ m * a' + b) := fun h => haF' ⟨haA', h⟩
        push Not at e1 e2
        obtain ⟨n, -, hn⟩ := e1
        obtain ⟨n', -, hn'⟩ := e2
        have h0 : (0 : ℤ) ≤ m * a + b := by rw [← hn]; positivity
        have h0' : (0 : ℤ) ≤ m * a' + b := by rw [← hn']; positivity
        have := congrArg (fun z : ℕ => (z : ℤ)) hEq
        simp only [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h0'] at this
        have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
        have := mul_left_cancel₀ hmz (add_right_cancel this)
        exact_mod_cast this
    have : (A ∩ Set.Iic X).ncard ≤ F.ncard + (B ∩ Set.Iic (m * X + K)).ncard := by omega
    exact_mod_cast this
  -- asymptotics
  have h1 := hB.comp_tendsto hφ
  have h2 : (fun X : ℕ => Real.sqrt (((m * X + K : ℕ)) : ℝ) /
      (Real.log (((m * X + K : ℕ)) : ℝ)) ^ 100) =O[atTop]
      (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100) := by
    refine Asymptotics.IsBigO.of_bound (Real.sqrt ((m : ℝ) + K)) ?_
    filter_upwards [eventually_ge_atTop 3] with X hX
    have hX3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
    have hlog1 : 1 ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9; norm_num at this; linarith
    have hK0 : (0 : ℝ) ≤ K := by positivity
    have hφX : (X : ℝ) ≤ ((m * X + K : ℕ) : ℝ) := by
      push_cast; nlinarith
    have hφX2 : ((m * X + K : ℕ) : ℝ) ≤ ((m : ℝ) + K) * X := by
      push_cast; nlinarith
    have hlogφ : Real.log X ≤ Real.log ((m * X + K : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) hφX
    have hsq : Real.sqrt ((m * X + K : ℕ) : ℝ) ≤ Real.sqrt ((m : ℝ) + K) * Real.sqrt X := by
      rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hφX2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    calc Real.sqrt ((m * X + K : ℕ) : ℝ) / Real.log ((m * X + K : ℕ) : ℝ) ^ 100
        ≤ Real.sqrt ((m : ℝ) + K) * Real.sqrt X / Real.log X ^ 100 := by
          apply div_le_div₀ (by positivity) hsq (pow_pos (by linarith) _)
            (pow_le_pow_left₀ (by linarith) hlogφ 100)
      _ = _ := by ring
  have h3 : (fun _ : ℕ => (F.ncard : ℝ)) =O[atTop]
      (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100) := by
    refine Asymptotics.IsBigO.of_bound (F.ncard : ℝ) ?_
    filter_upwards [sd_log_le_sqrt, eventually_ge_atTop 3] with X hX hX3
    have hX3' : (3 : ℝ) ≤ X := by exact_mod_cast hX3
    have hlog1 : 1 ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9; norm_num at this; linarith
    have hp100 : Real.log X ^ 100 ≤ Real.sqrt X :=
      (pow_le_pow_right₀ hlog1 (by norm_num)).trans hX
    have hg1 : 1 ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100 := by
      rw [le_div_iff₀ (pow_pos (by linarith) _)]; linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    have hF0 : (0 : ℝ) ≤ F.ncard := by positivity
    nlinarith
  have hsum := h3.add (h1.trans h2)
  refine Asymptotics.IsBigO.trans ?_ hsum
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun X => ?_)
  simp only [Function.comp_apply, one_mul, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact hcount X

/-- The conclusion of the target pulls back along `a ↦ m*a + b` up to finitely many
exceptions. -/
lemma concl_back (A B : Set ℕ) (m : ℕ) (hm : 0 < m) (b : ℤ)
    (hAB : {a ∈ A | ∀ n ∈ B, (n : ℤ) ≠ m * a + b}.Finite)
    (hB : ((fun X : ℕ => ((B ∩ Set.Iic X).ncard : ℝ)) ≪
        (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100))
      ∨ (∃ P : Polynomial ℚ, P.degree = 2 ∧
          {a ∈ B | ¬∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite)) :
    ((fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪
        (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100))
      ∨ (∃ P : Polynomial ℚ, P.degree = 2 ∧
          {a ∈ A | ¬∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite) := by
  rcases hB with hB | ⟨Q, hQ, hQf⟩
  · exact Or.inl (sparse_back A B m hm b hAB hB)
  right
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨Polynomial.C ((m : ℚ)⁻¹) * (Q - Polynomial.C (b : ℚ)), ?_, ?_⟩
  · rw [Polynomial.degree_C_mul (inv_ne_zero hmQ), Polynomial.degree_sub_C (by rw [hQ]; norm_num),
      hQ]
  set E := {a ∈ B | ¬∃ z : ℤ, (a : ℚ) = Q.eval (z : ℚ)} with hEdef
  have hinj : Function.Injective (fun a : ℕ => (m : ℤ) * a + b) := by
    intro x y h
    have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have := mul_left_cancel₀ hmz (add_right_cancel h)
    exact_mod_cast this
  have hG : ((fun a : ℕ => (m : ℤ) * a + b) ⁻¹' ((fun n : ℕ => (n : ℤ)) '' E)).Finite :=
    (hQf.image _).preimage (fun x _ y _ h => hinj h)
  refine (hAB.union hG).subset ?_
  rintro a ⟨haA, hna⟩
  by_contra hcon
  simp only [Set.mem_union, not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h1' : ¬ (∀ n ∈ B, (n : ℤ) ≠ m * a + b) := fun h => h1 ⟨haA, h⟩
  push Not at h1'
  obtain ⟨n, hnB, hn⟩ := h1'
  have hnE : n ∉ E := fun hE => h2 ⟨n, hE, hn⟩
  have hz : ∃ z : ℤ, (n : ℚ) = Q.eval (z : ℚ) := by
    by_contra hz
    exact hnE ⟨hnB, hz⟩
  obtain ⟨z, hz⟩ := hz
  apply hna
  refine ⟨z, ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub]
  rw [← hz]
  have hq : ((n : ℤ) : ℚ) = (((m : ℤ) * a + b : ℤ) : ℚ) := by rw [hn]
  push_cast at hq
  rw [hq]
  field_simp
  ring

lemma not_isSquare_two : ¬ IsSquare (2 : ℕ) := by
  rintro ⟨r, hr⟩
  rcases r with _ | _ | r
  · simp at hr
  · simp at hr
  · nlinarith

end transfer

open Filter

/-- **Structure step.** A non-sparse set satisfying the residue bound becomes, after an affine
map `a ↦ m*a + b` and up to finitely many exceptions, a subset of finitely many square cosets
`{c * y^2}` with `c ∈ C`. (It is implied by the target, with `C = {1}`, and is weaker since any
finite number of cosets is allowed.) -/
def H1 : Prop :=
  ∀ A : Set ℕ,
    (∀ᶠ p in atTop, Nat.Prime p →
      Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
    ((fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪
      (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100))
    ∨ ∃ m : ℕ, 0 < m ∧ ∃ b : ℤ, ∃ C : Finset ℕ,
        {a ∈ A | ¬ ∃ c ∈ C, ∃ y : ℕ, (m : ℤ) * a + b = (c : ℤ) * (y : ℤ) ^ 2}.Finite

/-- **Few-cosets step.** A set satisfying the residue bound and contained in finitely many square
cosets is sparse, or after a dilation `a ↦ d*a` lies, up to finitely many exceptions, in two
square cosets `{x^2} ∪ {c * y^2}`. -/
def H2 : Prop :=
  ∀ C : Finset ℕ, ∀ A : Set ℕ,
    A ⊆ {n | ∃ c ∈ C, ∃ y : ℕ, n = c * y ^ 2} →
    (∀ᶠ p in atTop, Nat.Prime p →
      Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
    ((fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪
      (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100))
    ∨ ∃ d : ℕ, 0 < d ∧ ∃ c : ℕ,
        {a ∈ A | ¬ (∃ x : ℕ, d * a = x ^ 2) ∧ ¬ (∃ y : ℕ, d * a = c * y ^ 2)}.Finite

theorem main : H1 → H2 → type_of% @Green47.green_47.variants.finite_exceptions := by
  intro h1 h2 A hA
  rcases h1 A hA with hs | ⟨m, hm, b, C, hfin⟩
  · exact Or.inl hs
  set A' : Set ℕ := {n | (∃ a ∈ A, (n : ℤ) = m * a + b) ∧ ∃ c ∈ C, ∃ y : ℕ, n = c * y ^ 2}
    with hA'def
  have hA' := adm_affine A m b hA A' (fun n hn => hn.1)
  apply concl_back A A' m hm b
  · refine hfin.subset ?_
    rintro a ⟨haA, hna⟩
    refine ⟨haA, ?_⟩
    rintro ⟨c, hc, y, hy⟩
    exact hna (c * y ^ 2) ⟨⟨a, haA, by push_cast; linarith⟩, c, hc, y, rfl⟩
      (by push_cast; linarith)
  rcases h2 C A' (fun n hn => hn.2) hA' with hs | ⟨d, hd, c, hfin2⟩
  · exact Or.inl hs
  obtain ⟨c', hc', hcc'⟩ : ∃ c' : ℕ, ¬ IsSquare c' ∧ (¬ IsSquare c → c' = c) := by
    by_cases h : IsSquare c
    · exact ⟨2, not_isSquare_two, fun h' => absurd h h'⟩
    · exact ⟨c, h, fun _ => rfl⟩
  set B : Set ℕ := {n | (∃ a ∈ A', n = d * a) ∧ ((∃ x, n = x ^ 2) ∨ ∃ y, n = c' * y ^ 2)}
    with hBdef
  have hB := adm_affine A' d 0 hA' B (fun n hn => by
    obtain ⟨⟨a, ha, rfl⟩, -⟩ := hn
    exact ⟨a, ha, by push_cast; ring⟩)
  have hBc := finite_exceptions_two_cosets c' hc' B (fun n hn => hn.2) hB
  apply concl_back A' B d hd 0 _ hBc
  refine hfin2.subset ?_
  rintro a ⟨haA, hna⟩
  refine ⟨haA, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact hna (d * a) ⟨⟨a, haA, rfl⟩, Or.inl ⟨x, hx⟩⟩ (by push_cast; ring)
  · rintro ⟨y, hy⟩
    by_cases hsq : IsSquare c
    · obtain ⟨r, hr⟩ := hsq
      exact hna (d * a) ⟨⟨a, haA, rfl⟩, Or.inl ⟨r * y, by rw [hy, hr]; ring⟩⟩ (by push_cast; ring)
    · exact hna (d * a) ⟨⟨a, haA, rfl⟩, Or.inr ⟨y, by rw [hcc' hsq]; exact hy⟩⟩
        (by push_cast; ring)

end OMA.R_Green47_green_47_variants_finite_exceptions_R2
