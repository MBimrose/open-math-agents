import OMAReductions.R_Erdos1052_erdos_1052_R13

/-!
# Hypothesis H1 of reduction `Erdos1052.erdos_1052.R13` (Erdos Problem 1052)

The reduction asks for three elementary number-theoretic bounds:

* the repeated-Euler ceiling `prod_{q in R} (1 + q^(-e q)) <= 520/441` for primes `q >= 5`
  with exponents `e q >= 2`;
* the universal `2`-adic budget bound `prod_{p in S} (1 + 1/p) <= (14/13)^B` for primes
  `p >= 7`, `p = 1 (mod 6)`, `B = sum_{p in S} v_2(p+1)`;
* the strict budget bound `B <= 15 => prod_{p in S} (1 + 1/p) < 7056/4225`.

All three are proved from scratch here: the first by splitting at `13` (the head product is
computed by `norm_num`, the tail is a telescoping product bound), the second by the per-prime
step `1 + 1/p <= (14/13)^(v_2(p+1))`, the third by a slot/position argument (a set of `k`
distinct primes `= 1 (mod 6)` has its product bounded by the product over the first `k` slots),
with the extremal case `|S| = 15` forcing every weight to be one, hence the class `1 (mod 12)`.
-/


namespace L04

open Finset



/-- An odd prime `p >= 7` satisfies `2 | p + 1`. -/
lemma two_dvd_succ {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : 2 ∣ 1 + p := by
  have h2 : p ≠ 2 := by
    intro h
    rw [h] at h7
    norm_num at h7
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
  exact ⟨k + 1, by rw [hk]; ring⟩

/-- For such a prime the `2`-adic exponent of `p + 1` is at least one. -/
lemma one_le_fact {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : 1 ≤ (1 + p).factorization 2 := by
  have hne : 1 + p ≠ 0 := by omega
  have hd : 2 ∣ 1 + p := two_dvd_succ hp h7
  exact (Nat.Prime.dvd_iff_one_le_factorization (by norm_num : Nat.Prime 2) hne).1 hd

/-- A product over a `k`-element set of naturals is at most the product over the
first `k` values of an antitone sequence. -/
lemma prod_le_prod_range_of_antitone {g : ℕ → ℚ}
    (hanti : ∀ i j, i ≤ j → g j ≤ g i) (h0 : ∀ i, 0 ≤ g i) (I : Finset ℕ) :
    ∏ i ∈ I, g i ≤ ∏ i ∈ Finset.range I.card, g i := by
  have key : ∀ k (I : Finset ℕ), I.card = k → ∏ i ∈ I, g i ≤ ∏ i ∈ Finset.range k, g i := by
    intro k
    induction k with
    | zero =>
        intro I hI
        have hI0 : I = ∅ := Finset.card_eq_zero.mp hI
        simp [hI0]
    | succ k ih =>
        intro I hI
        have hne : I.Nonempty := Finset.card_pos.mp (by omega)
        have hmem : I.max' hne ∈ I := Finset.max'_mem I hne
        have hcle : k ≤ I.max' hne := by
          have hsub : I ⊆ Finset.range (I.max' hne + 1) := by
            intro x hx
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' I x hx))
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_range] at hcard
          omega
        have hcarderase : (I.erase (I.max' hne)).card = k := by
          rw [Finset.card_erase_of_mem hmem]
          omega
        rw [← Finset.prod_erase_mul I g hmem, Finset.prod_range_succ]
        exact mul_le_mul (ih _ hcarderase) (hanti k _ hcle)
          (h0 (I.max' hne)) (Finset.prod_nonneg (fun i _ => h0 i))
  exact key I.card I rfl

/-- A product over a subset is at most the product over the whole set, when all
factors of the whole set are at least `1`. -/
lemma prod_le_prod_of_subset_of_one_le {ι : Type*} [DecidableEq ι] (s t : Finset ι) (f : ι → ℚ)
    (hsub : s ⊆ t) (h1 : ∀ x ∈ t, 1 ≤ f x) (h0 : ∀ x ∈ t, 0 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hsub (f := f)]
  have hsnonneg : (0 : ℚ) ≤ ∏ x ∈ s, f x := Finset.prod_nonneg (fun x hx => h0 x (hsub hx))
  have hone : (1 : ℚ) ≤ ∏ x ∈ t \ s, f x := by
    have := Finset.prod_le_prod (s := t \ s) (f := fun _ => (1 : ℚ)) (g := f)
      (fun x _ => by norm_num) (fun x hx => h1 x (Finset.mem_sdiff.mp hx).1)
    simpa using this
  exact le_mul_of_one_le_left hsnonneg hone

/-- Position bound: if every element of `S` is `r + d*i` for some `i`, the product
of `1 + 1/p` is at most the product over the first `|S|` values `r + d*i`. -/
lemma ap_prod_bound (S : Finset ℕ) (r d : ℕ) (hr : 1 ≤ r)
    (hS : ∀ p ∈ S, ∃ i, p = r + d * i) :
    ∏ p ∈ S, (1 + 1 / (p : ℚ))
      ≤ ∏ i ∈ Finset.range S.card, (1 + 1 / (((r + d * i : ℕ)) : ℚ)) := by
  classical
  choose f hf using hS
  let ff : ℕ → ℕ := fun p => if h : p ∈ S then f p h else 0
  have hff : ∀ (p : ℕ) (hp : p ∈ S), ff p = f p hp := by
    intro p hp
    simp only [ff, dif_pos hp]
  have hinj : ∀ (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ S), f p hp = f q hq → p = q := by
    intro p hp q hq heq
    rw [hf p hp, hf q hq, heq]
  have hanti : ∀ i j, i ≤ j →
      (1 + 1 / (((r + d * j : ℕ)) : ℚ)) ≤ (1 + 1 / (((r + d * i : ℕ)) : ℚ)) := by
    intro i j hij
    have hle : r + d * i ≤ r + d * j := by
      have := Nat.mul_le_mul_left d hij
      omega
    have hpos : (0 : ℚ) < (((r + d * i : ℕ)) : ℚ) := by
      have : 0 < r + d * i := by omega
      exact_mod_cast this
    have hcast : (((r + d * j : ℕ)) : ℚ) = ((r + d * i : ℕ) : ℚ) + ((r + d * j) - (r + d * i) : ℕ) := by
      push_cast [Nat.cast_sub hle]; ring
    have hmono : (1 : ℚ) / (((r + d * j : ℕ)) : ℚ) ≤ 1 / (((r + d * i : ℕ)) : ℚ) :=
      one_div_le_one_div_of_le hpos (by exact_mod_cast hle)
    linarith
  have h0 : ∀ i, (0 : ℚ) ≤ 1 + 1 / (((r + d * i : ℕ)) : ℚ) := by
    intro i; positivity
  have hinjff : ∀ x ∈ S, ∀ y ∈ S, ff x = ff y → x = y := by
    intro p hp q hq heq
    rw [hff p hp, hff q hq] at heq
    exact hinj p hp q hq heq
  have himg : ∏ p ∈ S, (1 + 1 / (p : ℚ))
      = ∏ i ∈ S.image ff, (1 + 1 / (((r + d * i : ℕ)) : ℚ)) := by
    rw [Finset.prod_image (g := ff) hinjff]
    apply Finset.prod_congr rfl
    intro p hp
    have h1 : p = r + d * ff p := by rw [hff p hp]; exact hf p hp
    conv_lhs => rw [h1]
  rw [himg]
  have hcard : (S.image ff).card = S.card := by
    rw [Finset.card_image_of_injOn]
    exact hinjff
  calc ∏ i ∈ S.image ff, (1 + 1 / (((r + d * i : ℕ)) : ℚ))
      ≤ ∏ i ∈ Finset.range (S.image ff).card, (1 + 1 / (((r + d * i : ℕ)) : ℚ)) :=
        prod_le_prod_range_of_antitone hanti h0 (S.image ff)
    _ = ∏ i ∈ Finset.range S.card, (1 + 1 / (((r + d * i : ℕ)) : ℚ)) := by rw [hcard]

/-- From `v_2(p+1) = 1` and `p ≡ 1 mod 6` we get `12 ∣ p - 1`. -/
lemma dvd_twelve_sub_one {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h6 : p % 6 = 1)
    (hv : (1 + p).factorization 2 = 1) : 12 ∣ p - 1 := by
  have hne : 1 + p ≠ 0 := by omega
  have hnot4 : ¬ (4 ∣ 1 + p) := by
    intro h4
    have h4' : 2 ^ 2 ∣ 1 + p := by rw [show (2:ℕ)^2 = 4 by norm_num]; exact h4
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 2) hne).1 h4'
    omega
  have h2dvd : 2 ∣ 1 + p := two_dvd_succ hp h7
  have hmod2 : (1 + p) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2dvd
  have hmod4 : (1 + p) % 4 ≠ 0 := fun h => hnot4 (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hmod4' : (1 + p) % 4 = 2 := by omega
  have h4 : 4 ∣ p - 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have h6' : 6 ∣ p - 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hlcm := Nat.lcm_dvd h4 h6'
  norm_num at hlcm
  exact hlcm

/-- The strict budget bound `(B2)`. -/
theorem budget_strict (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1)
    (hB : ∑ p ∈ S, (1 + p).factorization 2 ≤ 15) :
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) < 7056 / 4225 := by
  classical
  have hw1 : ∀ p ∈ S, 1 ≤ (1 + p).factorization 2 :=
    fun p hp => one_le_fact (hS p hp).1 (hS p hp).2.1
  have hcard15 : S.card ≤ 15 := by
    have hle : ∑ p ∈ S, (1 : ℕ) ≤ ∑ p ∈ S, (1 + p).factorization 2 :=
      Finset.sum_le_sum (fun p hp => hw1 p hp)
    simpa using le_trans hle hB
  rcases Nat.lt_or_ge S.card 15 with hlt | hge
  · -- at most 14 primes: position bound in the class `1 mod 6`
    have hclass : ∀ p ∈ S, ∃ i, p = 7 + 6 * i := by
      intro p hp
      obtain ⟨hp1, hp7, hp6⟩ := hS p hp
      exact ⟨(p - 7) / 6, by omega⟩
    have hbound := ap_prod_bound S 7 6 (by norm_num) hclass
    have hrange : (∏ i ∈ Finset.range S.card, (1 + 1 / (((7 + 6 * i : ℕ)) : ℚ)))
        ≤ ∏ i ∈ Finset.range 14, (1 + 1 / (((7 + 6 * i : ℕ)) : ℚ)) := by
      apply prod_le_prod_of_subset_of_one_le (s := Finset.range S.card) (t := Finset.range 14)
        (f := fun i => 1 + 1 / (((7 + 6 * i : ℕ)) : ℚ))
      · intro i hi
        exact Finset.mem_range.mpr (by
          have := Finset.mem_range.mp hi
          omega)
      · intro i _
        have : (0 : ℚ) ≤ 1 / (((7 + 6 * i : ℕ)) : ℚ) := by
          have hpos : (0 : ℚ) < (((7 + 6 * i : ℕ)) : ℚ) := by positivity
          positivity
        linarith
      · intro i _
        have hpos2 : (0 : ℚ) ≤ 1 / (((7 + 6 * i : ℕ)) : ℚ) := by positivity
        linarith
    have hnum : (∏ i ∈ Finset.range 14, (1 + 1 / (((7 + 6 * i : ℕ)) : ℚ)))
        < 7056 / 4225 := by
      have hval : (∏ i ∈ Finset.range 14, (1 + 1 / (((7 + 6 * i : ℕ)) : ℚ)))
          = 268435456 / 164988103 := by
        norm_num [Finset.prod_range_succ]
      rw [hval]; norm_num
    linarith
  · -- exactly 15 primes forces every weight to be 1, hence the class `1 mod 12`
    have h15 : S.card = 15 := le_antisymm hcard15 hge
    have hall1 : ∀ p ∈ S, (1 + p).factorization 2 = 1 := by
      intro p hp
      by_contra hne
      have h2 : 2 ≤ (1 + p).factorization 2 := by
        have := hw1 p hp; omega
      have hsplit : ∑ q ∈ S, (1 + q).factorization 2
          = (1 + p).factorization 2 + ∑ q ∈ S.erase p, (1 + q).factorization 2 :=
        (Finset.add_sum_erase S (fun q => (1 + q).factorization 2) hp).symm
      have hrest : (S.erase p).card ≤ ∑ q ∈ S.erase p, (1 + q).factorization 2 := by
        have hle : ∑ q ∈ S.erase p, (1 : ℕ) ≤ ∑ q ∈ S.erase p, (1 + q).factorization 2 :=
          Finset.sum_le_sum (fun q hq => hw1 q (Finset.mem_of_mem_erase hq))
        simpa using hle
      have hc : (S.erase p).card = 14 := by
        rw [Finset.card_erase_of_mem hp]
        omega
      omega
    have hclass : ∀ p ∈ S, ∃ i, p = 13 + 12 * i := by
      intro p hp
      obtain ⟨hp1, hp7, hp6⟩ := hS p hp
      have h12 : 12 ∣ p - 1 := dvd_twelve_sub_one hp1 hp7 hp6 (hall1 p hp)
      obtain ⟨j, hj⟩ := h12
      refine ⟨j - 1, ?_⟩
      have : 13 ≤ p := by omega
      omega
    have hbound := ap_prod_bound S 13 12 (by norm_num) hclass
    have hval : (∏ i ∈ Finset.range S.card, (1 + 1 / (((13 + 12 * i : ℕ)) : ℚ)))
        = ∏ i ∈ Finset.range 15, (1 + 1 / (((13 + 12 * i : ℕ)) : ℚ)) := by
      rw [h15]
    have hnum : (∏ i ∈ Finset.range 15, (1 + 1 / (((13 + 12 * i : ℕ)) : ℚ)))
        < 7056 / 4225 := by
      have hv2 : (∏ i ∈ Finset.range 15, (1 + 1 / (((13 + 12 * i : ℕ)) : ℚ)))
          = 1618378194944 / 1245978346327 := by
        norm_num [Finset.prod_range_succ]
      rw [hv2]; norm_num
    rw [hval] at hbound
    linarith



/-- Per-prime step: `1 + 1/p <= (14/13) ^ ((p+1).factorization 2)`. -/
lemma per_prime {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h6 : p % 6 = 1) :
    1 + 1 / (p : ℚ) ≤ (14 / 13 : ℚ) ^ ((1 + p).factorization 2) := by
  rcases eq_or_lt_of_le h7 with h | h
  · -- `p = 7`
    subst h
    have hf : (1 + 7).factorization 2 = 3 := by
      rw [show (7 + 1 : ℕ) = 2 ^ 3 by norm_num]
      exact Nat.factorization_pow_self (by norm_num : Nat.Prime 2)
    rw [hf]
    norm_num
  · -- `p >= 8`, and `p % 6 = 1`, `p` prime, `p` odd force `p >= 13`
    have hodd : p % 2 = 1 := by
      have h2 : p ≠ 2 := by omega
      obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
      omega
    have h13 : 13 ≤ p := by
      have hmod : p % 6 = 1 := h6
      have : p % 6 ≠ 0 := by omega
      omega
    have hv := one_le_fact hp (by omega : 7 ≤ p)
    have hbase : (1 : ℚ) ≤ 14 / 13 := by norm_num
    have h1 : 1 + 1 / (p : ℚ) ≤ 14 / 13 := by
      have hp0 : (0 : ℚ) < p := by
        have : (0 : ℕ) < p := hp.pos
        exact_mod_cast this
      have : (1 : ℚ) / p ≤ 1 / 13 := by
        apply one_div_le_one_div_of_le
        · norm_num
        · exact_mod_cast h13
      linarith
    calc 1 + 1 / (p : ℚ) ≤ 14 / 13 := h1
      _ = (14 / 13 : ℚ) ^ 1 := by norm_num
      _ ≤ (14 / 13 : ℚ) ^ ((1 + p).factorization 2) :=
          pow_le_pow_right₀ hbase hv

/-- (B1): the universal `(14/13) ^ B` budget bound. -/
theorem budget_pow (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1) :
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤
      (14 / 13 : ℚ) ^ (∑ p ∈ S, (1 + p).factorization 2) := by
  have hstep : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ (14 / 13 : ℚ) ^ ((1 + p).factorization 2) :=
    fun p hp => per_prime (hS p hp).1 (hS p hp).2.1 (hS p hp).2.2
  calc ∏ p ∈ S, (1 + 1 / (p : ℚ))
      ≤ ∏ p ∈ S, (14 / 13 : ℚ) ^ ((1 + p).factorization 2) :=
        prod_le_prod (fun p hp => by positivity) hstep
    _ = (14 / 13 : ℚ) ^ (∑ p ∈ S, (1 + p).factorization 2) :=
        prod_pow_eq_pow_sum S _ _



/-- The tail of `prod (1 + 1/n^2)` from `M+1` on is at most `(M+1)/M`. -/
lemma tail_prod_le (M N : ℕ) (hM : 2 ≤ M) (hN : M + 1 ≤ N) :
    ∏ n ∈ Finset.Ico (M + 1) N, (1 + 1 / (n : ℚ) ^ 2) ≤ ((M : ℚ) + 1) / (M : ℚ) := by
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
  have key : ∀ N, M + 1 ≤ N →
      ∏ n ∈ Finset.Ico (M + 1) N, (1 + 1 / (n : ℚ) ^ 2)
        ≤ ((M : ℚ) + 1) * ((N : ℚ) - 1) / ((M : ℚ) * (N : ℚ)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
        simp only [Finset.Ico_self, Finset.prod_empty]
        push_cast
        rw [le_div_iff₀ (by positivity)]
        ring_nf
        nlinarith [hMpos]
    | succ N hN ih =>
        have hN2 : (2 : ℕ) ≤ N := by omega
        have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
        push_cast
        rw [Finset.prod_Ico_succ_top hN]
        have h1 : (∏ n ∈ Finset.Ico (M + 1) N, (1 + 1 / (n : ℚ) ^ 2)) * (1 + 1 / (N : ℚ) ^ 2)
            ≤ (((M : ℚ) + 1) * ((N : ℚ) - 1) / ((M : ℚ) * (N : ℚ))) * (1 + 1 / (N : ℚ) ^ 2) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
        have h2 : (((M : ℚ) + 1) * ((N : ℚ) - 1) / ((M : ℚ) * (N : ℚ))) * (1 + 1 / (N : ℚ) ^ 2)
            ≤ ((M : ℚ) + 1) * ((N : ℚ) + 1 - 1) / ((M : ℚ) * ((N : ℚ) + 1)) := by
          have hden1 : (0 : ℚ) < (M : ℚ) * (N : ℚ) := by positivity
          have hden2 : (0 : ℚ) < (M : ℚ) * ((N : ℚ) + 1) := by positivity
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hden1 hden2]
          field_simp
          nlinarith [hMpos, hNpos, sq_nonneg ((N : ℚ)), sq_nonneg ((N : ℚ) ^ 2)]
        linarith
  calc ∏ n ∈ Finset.Ico (M + 1) N, (1 + 1 / (n : ℚ) ^ 2)
      ≤ ((M : ℚ) + 1) * ((N : ℚ) - 1) / ((M : ℚ) * (N : ℚ)) := key N hN
    _ ≤ ((M : ℚ) + 1) / (M : ℚ) := by
        have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
        rw [div_le_div_iff₀ (by positivity) hMpos]
        nlinarith [hMpos, hNpos]

/-- The repeated-Euler ceiling: `prod_{q in R} (1 + q^{-e q}) <= 520/441`. -/
theorem euler_ceiling (R : Finset ℕ) (e : ℕ → ℕ)
    (hR : ∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ 2 ≤ e q) :
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 520 / 441 := by
  have hf : ∀ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ (1 + 1 / (q : ℚ) ^ 2) := by
    intro q hq
    obtain ⟨hpq, hq5, he2⟩ := hR q hq
    have hq0 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
    have hle : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ (e q) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) he2
    have h2 : (0 : ℚ) < (q : ℚ) ^ 2 := by positivity
    have hq'pos : (0 : ℚ) < (q : ℚ) ^ (e q) := by positivity
    have hrec := one_div_le_one_div_of_le h2 hle
    have hcast : ((q ^ e q : ℕ) : ℚ) = (q : ℚ) ^ (e q) := by push_cast; ring
    rw [hcast]
    linarith [hrec]
  have hstep : ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ ∏ q ∈ R, (1 + 1 / (q : ℚ) ^ 2) :=
    Finset.prod_le_prod (fun q _ => by positivity) hf
  have hsmall : ∀ q ∈ R.filter (fun q => q ≤ 13), q ∈ ({5, 7, 11, 13} : Finset ℕ) := by
    intro q hq
    obtain ⟨hqR, hq13⟩ := Finset.mem_filter.mp hq
    obtain ⟨hpq, hq5, -⟩ := hR q hqR
    have hIcc : q ∈ Finset.Icc 5 13 := Finset.mem_Icc.mpr ⟨hq5, hq13⟩
    have hfilt : q ∈ (Finset.Icc 5 13).filter Nat.Prime := Finset.mem_filter.mpr ⟨hIcc, hpq⟩
    have hval : (Finset.Icc 5 13).filter Nat.Prime = ({5, 7, 11, 13} : Finset ℕ) := by decide
    rw [hval] at hfilt
    exact hfilt
  have hsplit : ∏ q ∈ R, (1 + 1 / (q : ℚ) ^ 2)
      = (∏ q ∈ R.filter (fun q => q ≤ 13), (1 + 1 / (q : ℚ) ^ 2))
        * (∏ q ∈ R.filter (fun q => ¬ q ≤ 13), (1 + 1 / (q : ℚ) ^ 2)) :=
    (Finset.prod_filter_mul_prod_filter_not R (fun q : ℕ => q ≤ 13)
      (fun q : ℕ => 1 + 1 / (q : ℚ) ^ 2)).symm
  have hA : ∏ q ∈ ({5, 7, 11, 13} : Finset ℕ), (1 + 1 / (q : ℚ) ^ 2) = 26962000 / 25050025 := by
    norm_num [Finset.prod_insert, Finset.prod_singleton]
  have hsmallle : (∏ q ∈ R.filter (fun q => q ≤ 13), (1 + 1 / (q : ℚ) ^ 2)) ≤ 26962000 / 25050025 := by
    have h := prod_le_prod_of_subset_of_one_le (R.filter (fun q => q ≤ 13))
      ({5, 7, 11, 13} : Finset ℕ) (fun q : ℕ => 1 + 1 / (q : ℚ) ^ 2)
      (fun q hq => hsmall q hq)
      (fun q _ => by
        have : (0 : ℚ) ≤ 1 / (q : ℚ) ^ 2 := by positivity
        linarith)
      (fun q _ => by positivity)
    rwa [hA] at h
  have hbigle : (∏ q ∈ R.filter (fun q => ¬ q ≤ 13), (1 + 1 / (q : ℚ) ^ 2)) ≤ 14 / 13 := by
    by_cases hempty : R.filter (fun q => ¬ q ≤ 13) = ∅
    · rw [hempty]; norm_num
    · have hsub : R.filter (fun q => ¬ q ≤ 13) ⊆ Finset.Ico 14 (R.sum id + 1) := by
        intro q hq
        obtain ⟨hqR, hqgt⟩ := Finset.mem_filter.mp hq
        have hq14 : 14 ≤ q := by omega
        have hqsum : q ≤ R.sum id :=
          Finset.single_le_sum (f := id) (fun x _ => by omega) hqR
        exact Finset.mem_Ico.mpr ⟨hq14, by omega⟩
      obtain ⟨q0, hq0⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨hq0R, hq0gt⟩ := Finset.mem_filter.mp hq0
      have hsum14 : 14 ≤ R.sum id :=
        le_trans (by omega : 14 ≤ q0) (Finset.single_le_sum (f := id) (fun x _ => by omega) hq0R)
      have htail := tail_prod_le 13 (R.sum id + 1) (by norm_num) (by omega)
      norm_num at htail
      have h := prod_le_prod_of_subset_of_one_le (R.filter (fun q => ¬ q ≤ 13))
        (Finset.Ico 14 (R.sum id + 1)) (fun q : ℕ => 1 + 1 / (q : ℚ) ^ 2) hsub
        (fun q _ => by
          have : (0 : ℚ) ≤ 1 / (q : ℚ) ^ 2 := by positivity
          linarith)
        (fun q _ => by positivity)
      exact h.trans (by simpa using htail)
  calc ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ))
      ≤ ∏ q ∈ R, (1 + 1 / (q : ℚ) ^ 2) := hstep
    _ = (∏ q ∈ R.filter (fun q => q ≤ 13), (1 + 1 / (q : ℚ) ^ 2))
          * (∏ q ∈ R.filter (fun q => ¬ q ≤ 13), (1 + 1 / (q : ℚ) ^ 2)) := hsplit
    _ ≤ (26962000 / 25050025) * (14 / 13) := by
        have hbig0 : (0 : ℚ) ≤ ∏ q ∈ R.filter (fun q => ¬ q ≤ 13), (1 + 1 / (q : ℚ) ^ 2) :=
          Finset.prod_nonneg (fun q _ => by positivity)
        exact mul_le_mul hsmallle hbigle hbig0 (by norm_num)
    _ ≤ 520 / 441 := by norm_num


end L04

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R13.H1 :=
  ⟨fun R e h => L04.euler_ceiling R e h,
   fun S hS => ⟨L04.budget_pow S hS, L04.budget_strict S hS⟩⟩
