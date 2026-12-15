-- Credit: @MBimrose
import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
# The third-prime range `17 ≤ p < 29`

Authors: MBimrose

Formalizes the proof of Wenjie Fang, arXiv:2207.12906v1
Adapted from proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H2.R1.H3.lean (Apache-2.0)
In this range only the pair `(p,q) = (17,19)` survives the cross-multiplied
abundance inequality, so the finite check has a single pair.

We prove hypothesis `H2` of the reduction
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H2.R1.H3.R1`.
-/

open ArithmeticFunction

namespace OMA.OddWeirdH2

open private
  primeCoordinates mem_primeCoordinates primeCoordinates_pairwise
  primeCoordinates_prime_pos primeCoordinates_prod
  from OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1

/- Elementary divisor-sum helpers -/

/-- `geom p e = 1 + p + ⋯ + p^e`. -/
def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geom p e + p ^ (e + 1)

lemma geom_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    geom p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [geom, isMultiplicative_sigma.map_one]
  | succ e ih =>
      rw [geom, ih, sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
      rw [Finset.sum_range_succ (fun k => p ^ k) (e + 1)]

lemma geom_succ (p e : ℕ) : geom p (e + 1) = 1 + p * geom p e := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
      change geom p (e + 1) + p ^ (e + 2) = 1 + p * (geom p e + p ^ (e + 1))
      rw [ih, pow_succ']
      ring

lemma geom_pred_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    geom p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
      simp only [geom, zero_add, pow_one, one_mul]
      omega
  | succ e ih =>
      rw [geom, add_mul, add_assoc, add_comm (p ^ (e + 1) * (p - 1)) 1, ← add_assoc, ih]
      have hmul : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * p := by
        calc p ^ (e + 1) + p ^ (e + 1) * (p - 1)
            = p ^ (e + 1) * (1 + (p - 1)) := by ring
          _ = p ^ (e + 1) * p := by rw [Nat.add_sub_of_le hp]
      rw [hmul, ← pow_succ]

lemma geom_pred_lt {p : ℕ} (hp : 1 < p) (e : ℕ) :
    geom p e * (p - 1) < p ^ e * p := by
  have h := geom_pred_add_one (by omega : 1 ≤ p) e
  rw [pow_succ] at h
  omega

lemma pow_le_geom (p e : ℕ) : p ^ e ≤ geom p e := by
  cases e with
  | zero => simp [geom]
  | succ e => simp [geom]

lemma geom_mono {p a b : ℕ} (h : a ≤ b) : geom p a ≤ geom p b := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (by simp [geom])

lemma geom_pos (p e : ℕ) : 0 < geom p e := by
  cases e with
  | zero => simp [geom]
  | succ e =>
    have := geom_pos p e
    simp only [geom]
    omega

lemma coprime_pow_of_lt {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime (p ^ a) (q ^ b) := by
  have h : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
    omega
  exact h.pow a b

lemma not_dvd_of_coprime_dvd {m p x : ℕ} (hp : p.Prime) (hcop : Nat.Coprime m p)
    (hxm : x ∣ m) : ¬ p ∣ x := by
  intro hpx
  have hpm : p ∣ m := hpx.trans hxm
  have h1 : p ∣ Nat.gcd p m := Nat.dvd_gcd (dvd_refl p) hpm
  rw [hcop.symm.gcd_eq_one] at h1
  exact hp.not_dvd_one h1

lemma deficient_sigma_lt {m : ℕ} (hm : m.Deficient) : sigma 1 m < 2 * m := by
  unfold Nat.Deficient at hm
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma pseudoperfect_of_excess_subset {n : ℕ} (hn : 0 < n) (ha : n.Abundant)
    (hsub : ∃ T ⊆ n.properDivisors, (∑ d ∈ T, d) = sigma 1 n - 2 * n) :
    n.Pseudoperfect := by
  obtain ⟨T, hT, hTsum⟩ := hsub
  have hab : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hab hTsum
  omega

lemma excess_bound_prime_pow {n u p e : ℕ}
    (hp : p.Prime) (hu : 0 < u) (he : 1 ≤ e) (hcop : Nat.Coprime u p)
    (hn : n = u * p ^ e) (hab : 2 * n ≤ sigma 1 n)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n + p ≤ sigma 1 u := by
  set m := u * p ^ (e - 1)
  have hm_pos : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hmp : m * p = n := by
    rw [hn]
    dsimp [m]
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel he]
  have hm_lt : m < n := by
    calc m = m * 1 := (mul_one m).symm
      _ < m * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hm_pos
      _ = n := hmp
  have hm_def : sigma 1 m < 2 * m :=
    deficient_sigma_lt (hprim m (Nat.mem_properDivisors.mpr ⟨⟨p, hmp.symm⟩, hm_lt⟩))
  have hsig_m : sigma 1 m = sigma 1 u * geom p (e - 1) := by
    dsimp [m]
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right _), ← geom_sigma hp]
  have hsig_n : sigma 1 n = sigma 1 u + p * sigma 1 m := by
    rw [hn, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right _), ← geom_sigma hp, hsig_m]
    have hg := geom_succ p (e - 1)
    rw [Nat.sub_add_cancel he] at hg
    rw [hg]
    ring
  have hpm : p * (sigma 1 m + 1) ≤ p * (2 * m) := Nat.mul_le_mul_left p (by omega)
  have h2n : p * (2 * m) = 2 * n := by rw [← hmp]; ring
  have hp_le : p * sigma 1 m + p ≤ 2 * n := by
    calc p * sigma 1 m + p = p * (sigma 1 m + 1) := by ring
      _ ≤ p * (2 * m) := hpm
      _ = 2 * n := h2n
  omega

lemma excess_lt_two_div_39 {n w a0 : ℕ}
    (ha0 : 3 ≤ a0) (hw : 0 < w) (hcop : Nat.Coprime 3 w)
    (hn : n = 3 ^ a0 * w) (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    39 * (sigma 1 n - 2 * n) < 2 * n := by
  set m := 3 ^ (a0 - 1) * w
  have hm_pos : 0 < m := Nat.mul_pos (pow_pos (by omega) _) hw
  have h3m : 3 * m = n := by
    rw [hn]
    dsimp [m]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a0)]
  have hm_lt : m < n := by omega
  have hm_def : sigma 1 m < 2 * m :=
    deficient_sigma_lt (hprim m (Nat.mem_properDivisors.mpr ⟨⟨3, by rw [← h3m, mul_comm]⟩, hm_lt⟩))
  have hsig_m : sigma 1 m = geom 3 (a0 - 1) * sigma 1 w := by
    dsimp [m]
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left _), ← geom_sigma Nat.prime_three]
  have hsig_n : sigma 1 n = geom 3 a0 * sigma 1 w := by
    rw [hn, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left _), ← geom_sigma Nat.prime_three]
  have h13_le : 13 ≤ geom 3 (a0 - 1) := by
    have h2 : geom 3 2 = 13 := by decide
    rw [← h2]
    exact geom_mono (by omega)
  have hps : geom 3 a0 = 1 + 3 * geom 3 (a0 - 1) := by
    have := geom_succ 3 (a0 - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ a0)] at this
  have h13_40 : 13 * geom 3 a0 ≤ 40 * geom 3 (a0 - 1) := by omega
  have h13n : 13 * sigma 1 n ≤ 40 * sigma 1 m := by
    rw [hsig_n, hsig_m]
    calc 13 * (geom 3 a0 * sigma 1 w)
        = (13 * geom 3 a0) * sigma 1 w := by ring
      _ ≤ (40 * geom 3 (a0 - 1)) * sigma 1 w := Nat.mul_le_mul_right _ h13_40
      _ = 40 * (geom 3 (a0 - 1) * sigma 1 w) := by ring
  omega

/- Coverage of multiples of three -/

/-- `Covers3 E S`: `E` has total sum `S`, and every multiple of three in `[0,S]`
is a subset sum of `E`. -/
def Covers3 (E : Finset ℕ) (S : ℕ) : Prop :=
  (∑ d ∈ E, d) = S ∧
    ∀ k : ℕ, 3 * k ≤ S → ∃ T ⊆ E, (∑ d ∈ T, d) = 3 * k

lemma covers3_insert {E : Finset ℕ} {S d : ℕ}
    (hcov : Covers3 E S) (hd_not : d ∉ E) (hd3 : 3 ∣ d) (hd_le : d ≤ S + 3) :
    Covers3 (insert d E) (S + d) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_insert hd_not, hcov.1, add_comm]
  · intro k hk
    by_cases hle : 3 * k ≤ S
    · obtain ⟨T, hTE, hTsum⟩ := hcov.2 k hle
      exact ⟨T, hTE.trans (Finset.subset_insert d E), hTsum⟩
    · obtain ⟨d', rfl⟩ := hd3
      have hkd : d' ≤ k := by omega
      have hrem : 3 * (k - d') ≤ S := by omega
      obtain ⟨T, hTE, hTsum⟩ := hcov.2 (k - d') hrem
      refine ⟨insert (3 * d') T, Finset.insert_subset_insert _ hTE, ?_⟩
      rw [Finset.sum_insert (fun hm => hd_not (hTE hm)), hTsum]
      omega

lemma covers3_small : Covers3 ({1, 3, 5, 9, 15} : Finset ℕ) 33 := by
  refine ⟨by decide, ?_⟩
  intro k hk
  have hk12 : k < 12 := by omega
  interval_cases k
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{1, 5}, by decide, by decide⟩
  · exact ⟨{9}, by decide, by decide⟩
  · exact ⟨{3, 9}, by decide, by decide⟩
  · exact ⟨{15}, by decide, by decide⟩
  · exact ⟨{3, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 15}, by decide, by decide⟩
  · exact ⟨{9, 15}, by decide, by decide⟩
  · exact ⟨{3, 9, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 9, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 9, 15}, by decide, by decide⟩

lemma covers3_base : Covers3 (3 ^ 3 * 5).properDivisors 105 := by
  have hset : (3 ^ 3 * 5).properDivisors = ({1, 3, 5, 9, 15, 27, 45} : Finset ℕ) := by decide
  rw [hset]
  have h1 : Covers3 (insert 27 ({1, 3, 5, 9, 15} : Finset ℕ)) 60 := by
    have := covers3_insert covers3_small (by decide : (27 : ℕ) ∉ ({1, 3, 5, 9, 15} : Finset ℕ))
      (by decide) (by decide)
    exact this
  have h2 : Covers3 (insert 45 (insert 27 ({1, 3, 5, 9, 15} : Finset ℕ))) 105 := by
    have := covers3_insert h1 (by decide : (45 : ℕ) ∉ insert 27 ({1, 3, 5, 9, 15} : Finset ℕ))
      (by decide) (by decide)
    exact this
  have hset2 : insert 45 (insert 27 ({1, 3, 5, 9, 15} : Finset ℕ)) =
      ({1, 3, 5, 9, 15, 27, 45} : Finset ℕ) := by
    ext x
    simp
    tauto
  rw [hset2] at h2
  exact h2

lemma covers3_three_pow_five {a : ℕ} (ha : 3 ≤ a) :
    Covers3 (3 ^ a * 5).properDivisors (4 * 3 ^ a - 3) := by
  induction a, ha using Nat.le_induction with
  | base => exact covers3_base
  | succ k hk ih =>
    have hdivs : (3 ^ (k + 1) * 5).properDivisors =
        insert (5 * 3 ^ k) (insert (3 ^ (k + 1)) (3 ^ k * 5).properDivisors) := by
      ext d
      simp only [Finset.mem_insert, Nat.mem_properDivisors]
      constructor
      · rintro ⟨hdvd, hlt⟩
        obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp hdvd
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hx
        rcases (Nat.dvd_prime Nat.prime_five).mp hy with rfl | rfl
        · rw [mul_one]
          by_cases hia : i = k + 1
          · right; left; rw [hia]
          · right; right
            have hle : i ≤ k := by omega
            refine ⟨dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 hle) 5, ?_⟩
            have h1 : 3 ^ i ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hle
            have hpos : 0 < 3 ^ k := pow_pos (by omega) k
            omega
        · by_cases hia : i = k + 1
          · subst hia; omega
          · by_cases hi_eq : i = k
            · left; rw [hi_eq, mul_comm]
            · right; right
              have hlt_a : i < k := by omega
              refine ⟨mul_dvd_mul_right (Nat.pow_dvd_pow 3 hlt_a.le) 5, ?_⟩
              have hpow : 3 ^ i < 3 ^ k := Nat.pow_lt_pow_right (by omega) hlt_a
              omega
      · rintro (rfl | rfl | ⟨hdvd, hlt⟩)
        · refine ⟨⟨3, by rw [pow_succ]; ring⟩, ?_⟩
          have hpos : 0 < 3 ^ k := pow_pos (by omega) k
          rw [pow_succ]; omega
        · refine ⟨⟨5, rfl⟩, ?_⟩
          have hpos : 0 < 3 ^ (k + 1) := pow_pos (by omega) (k + 1)
          omega
        · refine ⟨hdvd.trans ⟨3, by rw [pow_succ]; ring⟩, ?_⟩
          have hpos : 0 < 3 ^ k := pow_pos (by omega) k
          rw [pow_succ]; omega
    rw [hdivs]
    have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    have hnot1 : 3 ^ (k + 1) ∉ (3 ^ k * 5).properDivisors := by
      intro hmem
      have hdvd := (Nat.mem_properDivisors.mp hmem).1
      rw [pow_succ] at hdvd
      have h35 : 3 ∣ 5 := (Nat.mul_dvd_mul_iff_left (pow_pos (by omega) k)).mp hdvd
      omega
    have hnot2 : 5 * 3 ^ k ∉ insert (3 ^ (k + 1)) (3 ^ k * 5).properDivisors := by
      simp only [Finset.mem_insert, Nat.mem_properDivisors, not_or]
      refine ⟨?_, fun h => by omega⟩
      rw [pow_succ]
      intro heq
      have h53 : 5 = 3 := Nat.mul_right_cancel (pow_pos (by omega : 0 < 3) k) (by linarith)
      omega
    have hd1 : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (Nat.succ_ne_zero k)
    have hd2 : 3 ∣ 5 * 3 ^ k := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 5
    have h1 := covers3_insert ih hnot1 hd1 (by rw [pow_succ]; omega)
    have h2 := covers3_insert h1 hnot2 hd2 (by rw [pow_succ]; omega)
    have hsum : 4 * 3 ^ k - 3 + 3 ^ (k + 1) + 5 * 3 ^ k = 4 * 3 ^ (k + 1) - 3 := by
      rw [pow_succ]; omega
    rwa [hsum] at h2

/-- Sums lifted by powers `p^0, …, p^e`. -/
def liftPow (E : Finset ℕ) (p : ℕ) : ℕ → Finset ℕ
  | 0 => E
  | e + 1 => E ∪ (liftPow E p e).image (fun x => p * x)

lemma mem_liftPow {E : Finset ℕ} {p e d : ℕ} :
    d ∈ liftPow E p e ↔ ∃ j ≤ e, ∃ x ∈ E, d = p ^ j * x := by
  induction e generalizing d with
  | zero => simp [liftPow]
  | succ e ih =>
      simp only [liftPow, Finset.mem_union, Finset.mem_image, ih]
      constructor
      · rintro (hx | ⟨y, ⟨j, hj, x, hx, rfl⟩, rfl⟩)
        · exact ⟨0, Nat.zero_le _, d, hx, by simp⟩
        · exact ⟨j + 1, Nat.succ_le_succ hj, x, hx, by rw [pow_succ', mul_assoc]⟩
      · rintro ⟨j, hj, x, hx, rfl⟩
        cases j with
        | zero => left; simpa using hx
        | succ j =>
          right
          exact ⟨p ^ j * x, ⟨j, Nat.le_of_succ_le_succ hj, x, hx, rfl⟩, by rw [pow_succ', mul_assoc]⟩

lemma liftPow_subset_properDivisors {E : Finset ℕ} {m p e : ℕ}
    (hp : 0 < p) (hE : E ⊆ m.properDivisors) :
    liftPow E p e ⊆ (m * p ^ e).properDivisors := by
  intro d hd
  obtain ⟨j, hj, x, hx, rfl⟩ := mem_liftPow.mp hd
  obtain ⟨hxm, hxlt⟩ := Nat.mem_properDivisors.mp (hE hx)
  rw [Nat.mem_properDivisors]
  refine ⟨?_, ?_⟩
  · rw [mul_comm]
    exact mul_dvd_mul hxm (Nat.pow_dvd_pow p hj)
  · calc p ^ j * x < p ^ j * m := Nat.mul_lt_mul_of_pos_left hxlt (pow_pos hp j)
      _ = m * p ^ j := mul_comm _ _
      _ ≤ m * p ^ e := Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp hj)

lemma covers3_lift {E : Finset ℕ} {S p : ℕ}
    (hp : 1 < p) (hcov : Covers3 E S) (hS3 : 3 ∣ S)
    (hfree : ∀ x ∈ E, ¬ p ∣ x) (hstep : 3 * (p - 1) ≤ S) :
    ∀ e : ℕ, Covers3 (liftPow E p e) (geom p e * S) := by
  intro e
  induction e with
  | zero => simpa [liftPow, geom] using hcov
  | succ e ih =>
    have hdisj : Disjoint E ((liftPow E p e).image (fun y => p * y)) := by
      rw [Finset.disjoint_left]
      intro x hx himg
      obtain ⟨y, _, hxy⟩ := Finset.mem_image.mp himg
      rw [← hxy] at hx
      exact hfree (p * y) hx ⟨y, rfl⟩
    have hinj : Function.Injective (fun y : ℕ => p * y) :=
      fun _ _ h => Nat.mul_left_cancel (by omega) h
    refine ⟨?_, ?_⟩
    · have hsum_img : (∑ y ∈ (liftPow E p e).image (fun y => p * y), y) =
          p * (geom p e * S) := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h), ← Finset.mul_sum, ih.1]
      rw [liftPow, Finset.sum_union hdisj, hcov.1, hsum_img, geom_succ]
      ring
    · intro k hk
      obtain ⟨s0, hs0⟩ := hS3
      have hS_prev : geom p e * S = 3 * (geom p e * s0) := by rw [hs0]; ring
      set sp := geom p e * s0
      have hk_le : k ≤ s0 + p * sp := by
        rw [geom_succ] at hk
        have hrew : (1 + p * geom p e) * S = 3 * (s0 + p * sp) := by
          dsimp [sp]
          rw [hs0]
          ring
        omega
      by_cases hdiv : k / p ≤ sp
      · have ha_le : 3 * (k / p) ≤ geom p e * S := by rw [hS_prev]; omega
        have hb_le : 3 * (k % p) ≤ S := by
          have hmod : k % p ≤ p - 1 := by
            have := Nat.mod_lt k (by omega : 0 < p)
            omega
          omega
        obtain ⟨T1, hT1, hT1sum⟩ := ih.2 (k / p) ha_le
        obtain ⟨T0, hT0, hT0sum⟩ := hcov.2 (k % p) hb_le
        have hdisjT : Disjoint T0 (T1.image (fun y => p * y)) :=
          hdisj.mono hT0 (Finset.image_subset_image hT1)
        refine ⟨T0 ∪ T1.image (fun y => p * y),
          Finset.union_subset_union hT0 (Finset.image_subset_image hT1), ?_⟩
        rw [Finset.sum_union hdisjT, hT0sum,
          Finset.sum_image (fun a _ b _ h => hinj h), ← Finset.mul_sum, hT1sum]
        have hdm := Nat.div_add_mod k p
        calc 3 * (k % p) + p * (3 * (k / p))
            = 3 * (p * (k / p) + k % p) := by ring
          _ = 3 * k := by rw [hdm]
      · have hpa_le : p * sp ≤ k := by
          have h1 : sp + 1 ≤ k / p := by omega
          have h2 : p * sp + p ≤ p * (k / p) := by
            calc p * sp + p = p * (sp + 1) := by ring
              _ ≤ p * (k / p) := Nat.mul_le_mul_left p h1
          have hk_eq : p * (k / p) + k % p = k := Nat.div_add_mod k p
          omega
        have ha_le : 3 * sp ≤ geom p e * S := by rw [hS_prev]
        have hb_le : 3 * (k - p * sp) ≤ S := by rw [hs0]; omega
        obtain ⟨T1, hT1, hT1sum⟩ := ih.2 sp ha_le
        obtain ⟨T0, hT0, hT0sum⟩ := hcov.2 (k - p * sp) hb_le
        have hdisjT : Disjoint T0 (T1.image (fun y => p * y)) :=
          hdisj.mono hT0 (Finset.image_subset_image hT1)
        refine ⟨T0 ∪ T1.image (fun y => p * y),
          Finset.union_subset_union hT0 (Finset.image_subset_image hT1), ?_⟩
        rw [Finset.sum_union hdisjT, hT0sum,
          Finset.sum_image (fun a _ b _ h => hinj h), ← Finset.mul_sum, hT1sum]
        calc 3 * (k - p * sp) + p * (3 * sp)
            = 3 * ((k - p * sp) + p * sp) := by ring
          _ = 3 * k := by rw [Nat.sub_add_cancel hpa_le]

lemma covers3_union {E G : Finset ℕ} {S : ℕ}
    (hcov : Covers3 E S) (hdisj : Disjoint E G)
    (hG : ∀ d ∈ G, 3 ∣ d ∧ d ≤ S) :
    Covers3 (E ∪ G) (S + ∑ d ∈ G, d) := by
  induction G using Finset.induction_on with
  | empty => simpa using hcov
  | @insert a G' ha ih =>
    have hdisj' : Disjoint E G' := hdisj.mono_right (Finset.subset_insert a G')
    have haE : a ∉ E := fun h => (Finset.disjoint_left.mp hdisj h) (Finset.mem_insert_self a G')
    have hG' : ∀ d ∈ G', 3 ∣ d ∧ d ≤ S := fun d hd => hG d (Finset.mem_insert_of_mem hd)
    have hprev := ih hdisj' hG'
    have ha_props := hG a (Finset.mem_insert_self a G')
    have ha_not : a ∉ E ∪ G' := by simp [haE, ha]
    have hins := covers3_insert hprev ha_not ha_props.1 (by omega)
    have hset : insert a (E ∪ G') = E ∪ insert a G' := by rw [Finset.union_insert]
    have hbound : S + (∑ d ∈ G', d) + a = S + ∑ d ∈ insert a G', d := by
      rw [Finset.sum_insert ha]
      omega
    rwa [hset, hbound] at hins

lemma covers3_fill {u : ℕ} {E : Finset ℕ} {S : ℕ}
    (hsub : E ⊆ u.properDivisors) (hcov : Covers3 E S)
    (hrem : ∀ d ∈ u.properDivisors \ E, 3 ∣ d ∧ d ≤ S) :
    Covers3 u.properDivisors (sigma 1 u - u) := by
  have hdisj : Disjoint E (u.properDivisors \ E) := by
    rw [Finset.disjoint_left]
    intro x hxE hxDiff
    exact (Finset.mem_sdiff.mp hxDiff).2 hxE
  have hfill := covers3_union hcov hdisj hrem
  rw [Finset.union_sdiff_of_subset hsub] at hfill
  have htot : S + ∑ d ∈ u.properDivisors \ E, d = sigma 1 u - u := by
    have h1 := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
    rw [hcov.1] at h1
    have h2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    rw [sigma_one_apply]
    omega
  rwa [htot] at hfill

/- ## The finite obstruction for the single pair `(17,19)` -/

def smallOK : Bool :=
  ([3, 4, 5, 6, 7, 8, 9] : List ℕ).all fun a0 =>
    ([1, 2, 3] : List ℕ).all fun a2 =>
      ([1, 2, 3] : List ℕ).all fun a3 =>
        let u := 3 ^ a0 * 5 * 17 ^ a2 * 19 ^ a3
        let s := geom 3 a0 * 6 * geom 17 a2 * geom 19 a3
        decide (21000000 ≤ u ∨ 2 * u ≤ s ∨ 13 ≤ 2 * u - s)

lemma smallOK_true : smallOK = true := by decide

lemma no_small_def_17_19 {a0 a2 a3 : ℕ}
    (ha0 : 3 ≤ a0) (ha0le : a0 ≤ 9)
    (ha2 : 1 ≤ a2) (ha2le : a2 ≤ 3)
    (ha3 : 1 ≤ a3) (ha3le : a3 ≤ 3)
    (hu : 3 ^ a0 * 5 * 17 ^ a2 * 19 ^ a3 < 21000000)
    (hdef : geom 3 a0 * 6 * geom 17 a2 * geom 19 a3 <
      2 * (3 ^ a0 * 5 * 17 ^ a2 * 19 ^ a3)) :
    13 ≤ 2 * (3 ^ a0 * 5 * 17 ^ a2 * 19 ^ a3) -
      geom 3 a0 * 6 * geom 17 a2 * geom 19 a3 := by
  have ha0_mem : a0 ∈ ([3, 4, 5, 6, 7, 8, 9] : List ℕ) := by simp; omega
  have ha2_mem : a2 ∈ ([1, 2, 3] : List ℕ) := by simp; omega
  have ha3_mem : a3 ∈ ([1, 2, 3] : List ℕ) := by simp; omega
  have h1 := List.all_eq_true.mp smallOK_true a0 ha0_mem
  have h2 := List.all_eq_true.mp h1 a2 ha2_mem
  have h3 := List.all_eq_true.mp h2 a3 ha3_mem
  simp only [decide_eq_true_eq] at h3
  omega

lemma pair_cases {p q : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) (hp29 : p < 29)
    (hq : q.Prime) (hpq : p < q)
    (hineq : 87198 * (10 * (p - 1) * (q - 1)) < 43605 * (18 * p * q)) :
    p = 17 ∧ q = 19 := by
  have hq1 : 1 ≤ q := by omega
  interval_cases p <;> try norm_num at hp
  · have hqle : q ≤ 22 := by omega
    interval_cases q <;> norm_num at hq
    exact ⟨rfl, rfl⟩
  · have hqle : q ≤ 20 := by omega
    interval_cases q <;> norm_num at hq
  · omega

/- ## The step from the prefix through `r` -/

lemma r_step {n p q r s a0 a2 a3 a4 a5 : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp17 : 17 ≤ p) (hp29 : p < 29) (hpq : p < q) (hrs : r < s)
    (ha0 : 3 ≤ a0) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hsize : n < 10 ^ 21) (hab : 2 * n < sigma 1 n)
    (hn_u2 : n = (3 ^ a0 * 5 * p ^ a2 * q ^ a3) * (r ^ a4 * s ^ a5))
    (hsig_u2 : sigma 1 (3 ^ a0 * 5 * p ^ a2 * q ^ a3) =
      geom 3 a0 * 6 * geom p a2 * geom q a3)
    (hsig_n : sigma 1 n =
      sigma 1 (3 ^ a0 * 5 * p ^ a2 * q ^ a3) * geom r a4 * geom s a5)
    (h3_u2 : 3 ∣ 3 ^ a0 * 5 * p ^ a2 * q ^ a3)
    (h6_sig_u2 : 6 ∣ sigma 1 (3 ^ a0 * 5 * p ^ a2 * q ^ a3))
    (hu2_def : sigma 1 (3 ^ a0 * 5 * p ^ a2 * q ^ a3) <
      2 * (3 ^ a0 * 5 * p ^ a2 * q ^ a3))
    (h9Su2 : 7 * (3 ^ a0 * 5 * p ^ a2 * q ^ a3) ≤
      9 * (sigma 1 (3 ^ a0 * 5 * p ^ a2 * q ^ a3) - 3 ^ a0 * 5 * p ^ a2 * q ^ a3)) :
    3 * (r - 1) ≤
      sigma 1 (3 ^ a0 * 5 * p ^ a2 * q ^ a3) - 3 ^ a0 * 5 * p ^ a2 * q ^ a3 := by
  set u2 := 3 ^ a0 * 5 * p ^ a2 * q ^ a3
  have hq19 : 19 ≤ q := by
    have hq18 : q ≠ 18 := by
      intro h
      subst h
      norm_num at hq
    omega
  by_contra hr_big
  push Not at hr_big
  set D2 := 2 * u2 - sigma 1 u2
  have hD2_pos : 0 < D2 := by omega
  have h6_D2 : 6 ∣ D2 := Nat.dvd_sub (mul_dvd_mul_left 2 h3_u2) h6_sig_u2
  have hbr := geom_pred_lt hr.one_lt a4
  have hbs := geom_pred_lt hs.one_lt a5
  have hmul_rs : (geom r a4 * (r - 1)) * (geom s a5 * (s - 1)) <
      (r ^ a4 * r) * (s ^ a5 * s) := Nat.mul_lt_mul'' hbr hbs
  have hsu2_pos : 0 < sigma 1 u2 := by
    rw [hsig_u2]
    have := geom_pos 3 a0
    have := geom_pos p a2
    have := geom_pos q a3
    positivity
  have hlt_full := Nat.mul_lt_mul_of_pos_left hmul_rs hsu2_pos
  have h1 : sigma 1 n * ((r - 1) * (s - 1)) =
      sigma 1 u2 * ((geom r a4 * (r - 1)) * (geom s a5 * (s - 1))) := by
    rw [hsig_n]
    ring
  have h2 : sigma 1 u2 * ((r ^ a4 * r) * (s ^ a5 * s)) =
      (sigma 1 u2 * r * s) * (r ^ a4 * s ^ a5) := by ring
  have h2n_lt : 2 * n * ((r - 1) * (s - 1)) < sigma 1 n * ((r - 1) * (s - 1)) :=
    Nat.mul_lt_mul_of_pos_right hab
      (Nat.mul_pos (by have := hr.one_lt; omega) (by have := hs.one_lt; omega))
  have hn_rw : 2 * n * ((r - 1) * (s - 1)) =
      (2 * u2 * (r - 1) * (s - 1)) * (r ^ a4 * s ^ a5) := by
    rw [hn_u2]
    dsimp [u2]
    ring
  have hleft : (2 * u2 * (r - 1) * (s - 1)) * (r ^ a4 * s ^ a5) <
      (sigma 1 u2 * r * s) * (r ^ a4 * s ^ a5) := by
    linarith only [h2n_lt, hn_rw, h1, h2, hlt_full]
  have hcore : 2 * u2 * (r - 1) * (s - 1) < sigma 1 u2 * r * s :=
    Nat.lt_of_mul_lt_mul_right hleft
  have hD2_rs : D2 * (r * s) < 2 * u2 * (r + s) := by
    have heq1 : sigma 1 u2 + D2 = 2 * u2 := by omega
    set r1 := r - 1
    set s1 := s - 1
    have hr_eq : r = r1 + 1 := by have := hr.pos; omega
    have hs_eq : s = s1 + 1 := by have := hs.pos; omega
    rw [hr_eq, hs_eq] at hcore ⊢
    have hmul : (sigma 1 u2 + D2) * ((r1 + 1) * (s1 + 1)) =
        2 * u2 * ((r1 + 1) * (s1 + 1)) := congrArg (· * ((r1 + 1) * (s1 + 1))) heq1
    have hexp1 : (sigma 1 u2 + D2) * ((r1 + 1) * (s1 + 1)) =
        sigma 1 u2 * (r1 + 1) * (s1 + 1) + D2 * ((r1 + 1) * (s1 + 1)) := by ring
    have hexp2 : 2 * u2 * ((r1 + 1) * (s1 + 1)) =
        2 * u2 * r1 * s1 + 2 * u2 * (r1 + s1 + 1) := by ring
    have hexp3 : 2 * u2 * (r1 + s1 + 1) ≤ 2 * u2 * (r1 + 1 + (s1 + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hD2_r : D2 * r < 4 * u2 := by
    have h1' : r + s < 2 * s := by omega
    have hu2_pos : 0 < u2 := by omega
    have h2' : 2 * u2 * (r + s) < 2 * u2 * (2 * s) :=
      Nat.mul_lt_mul_of_pos_left h1' (by omega)
    have h3' : (D2 * r) * s < (4 * u2) * s := by
      calc (D2 * r) * s = D2 * (r * s) := by ring
        _ < 2 * u2 * (r + s) := hD2_rs
        _ < 2 * u2 * (2 * s) := h2'
        _ = (4 * u2) * s := by ring
    exact Nat.lt_of_mul_lt_mul_right h3'
  have hD2_le12 : D2 ≤ 12 := by
    have h7 : 7 * u2 < 27 * r := by omega
    have h8 : (7 * D2) * u2 < 108 * u2 := by
      calc (7 * D2) * u2 = D2 * (7 * u2) := by ring
        _ < D2 * (27 * r) := Nat.mul_lt_mul_of_pos_left h7 hD2_pos
        _ = 27 * (D2 * r) := by ring
        _ < 27 * (4 * u2) := Nat.mul_lt_mul_of_pos_left hD2_r (by omega)
        _ = 108 * u2 := by ring
    have h9 : 7 * D2 < 108 := Nat.lt_of_mul_lt_mul_right h8
    obtain ⟨k, hk⟩ := h6_D2
    omega
  have h3r : u2 - 8 ≤ 3 * r := by omega
  have h3s : u2 - 5 ≤ 3 * s := by omega
  have hu2_ge : 43605 ≤ u2 := by
    have h3a : 27 ≤ 3 ^ a0 := by
      calc 27 = 3 ^ 3 := by decide
        _ ≤ 3 ^ a0 := Nat.pow_le_pow_right (by omega) ha0
    have hp_le : 17 ≤ p ^ a2 := le_trans hp17 (Nat.le_self_pow (by omega) p)
    have hq_le : 19 ≤ q ^ a3 := le_trans hq19 (Nat.le_self_pow (by omega) q)
    dsimp [u2]
    calc 43605 = 27 * 5 * 17 * 19 := by decide
      _ ≤ 3 ^ a0 * 5 * p ^ a2 * q ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 5 h3a) hp_le) hq_le
  have hu2_lt : u2 < 21000000 := by
    by_contra hbig
    push Not at hbig
    have hurs : u2 * r * s ≤ n := by
      rw [hn_u2]
      have hr_le : r ≤ r ^ a4 := Nat.le_self_pow (by omega) r
      have hs_le : s ≤ s ^ a5 := Nat.le_self_pow (by omega) s
      calc u2 * r * s = u2 * (r * s) := by ring
        _ ≤ u2 * (r ^ a4 * s ^ a5) := Nat.mul_le_mul_left u2 (Nat.mul_le_mul hr_le hs_le)
    have h9n : u2 * (u2 - 8) * (u2 - 5) ≤ 9 * n := by
      calc u2 * (u2 - 8) * (u2 - 5)
          = u2 * ((u2 - 8) * (u2 - 5)) := by ring
        _ ≤ u2 * ((3 * r) * (3 * s)) := Nat.mul_le_mul_left u2 (Nat.mul_le_mul h3r h3s)
        _ = 9 * (u2 * r * s) := by ring
        _ ≤ 9 * n := Nat.mul_le_mul_left 9 hurs
    have hcube : 9 * 10 ^ 21 ≤ u2 * (u2 - 8) * (u2 - 5) := by
      have hc1 : 21000000 - 8 ≤ u2 - 8 := by omega
      have hc2 : 21000000 - 5 ≤ u2 - 5 := by omega
      calc 9 * 10 ^ 21 ≤ 21000000 * (21000000 - 8) * (21000000 - 5) := by decide
        _ ≤ u2 * (u2 - 8) * (u2 - 5) := Nat.mul_le_mul (Nat.mul_le_mul hbig hc1) hc2
    omega
  have hu2_ab_ub : sigma 1 u2 * (10 * (p - 1) * (q - 1)) < u2 * (18 * p * q) := by
    have b3 := geom_pred_lt (by omega : 1 < 3) a0
    have bp := geom_pred_lt hp.one_lt a2
    have bq := geom_pred_lt hq.one_lt a3
    have hm := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' b3 bp) bq
    rw [hsig_u2]
    dsimp [u2]
    calc geom 3 a0 * 6 * geom p a2 * geom q a3 * (10 * (p - 1) * (q - 1))
        = 30 * ((geom 3 a0 * 2) * (geom p a2 * (p - 1)) * (geom q a3 * (q - 1))) := by ring
      _ < 30 * ((3 ^ a0 * 3) * (p ^ a2 * p) * (q ^ a3 * q)) :=
          Nat.mul_lt_mul_of_pos_left hm (by omega)
      _ = 3 ^ a0 * 5 * p ^ a2 * q ^ a3 * (18 * p * q) := by ring
  have h1_pq : (2 * u2 - 12) * (10 * (p - 1) * (q - 1)) < u2 * (18 * p * q) := by
    have hge : 2 * u2 - 12 ≤ sigma 1 u2 := by omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hge) hu2_ab_ub
  have hlin : 87198 * u2 ≤ 43605 * (2 * u2 - 12) := by omega
  have hmul1 : (87198 * u2) * (10 * (p - 1) * (q - 1)) ≤
      (43605 * (2 * u2 - 12)) * (10 * (p - 1) * (q - 1)) :=
    Nat.mul_le_mul_right _ hlin
  have hmul2 : (43605 * (2 * u2 - 12)) * (10 * (p - 1) * (q - 1)) <
      43605 * (u2 * (18 * p * q)) := by
    have := Nat.mul_lt_mul_of_pos_left h1_pq (by decide : 0 < 43605)
    calc (43605 * (2 * u2 - 12)) * (10 * (p - 1) * (q - 1))
        = 43605 * ((2 * u2 - 12) * (10 * (p - 1) * (q - 1))) := by ring
      _ < 43605 * (u2 * (18 * p * q)) := this
  have hcomb : (87198 * (10 * (p - 1) * (q - 1))) * u2 <
      (43605 * (18 * p * q)) * u2 := by
    calc (87198 * (10 * (p - 1) * (q - 1))) * u2
        = (87198 * u2) * (10 * (p - 1) * (q - 1)) := by ring
      _ ≤ (43605 * (2 * u2 - 12)) * (10 * (p - 1) * (q - 1)) := hmul1
      _ < 43605 * (u2 * (18 * p * q)) := hmul2
      _ = (43605 * (18 * p * q)) * u2 := by ring
  have hineq : 87198 * (10 * (p - 1) * (q - 1)) < 43605 * (18 * p * q) :=
    Nat.lt_of_mul_lt_mul_right hcomb
  obtain ⟨hp_eq, hq_eq⟩ := pair_cases hp hp17 hp29 hq hpq hineq
  subst p
  subst q
  have ha0_le : a0 ≤ 9 := by
    by_contra h
    have h1 : 3 ^ 10 ≤ 3 ^ a0 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 17 ≤ 17 ^ a2 := Nat.le_self_pow (by omega) 17
    have h3 : 19 ≤ 19 ^ a3 := Nat.le_self_pow (by omega) 19
    have hprod : 3 ^ 10 * 5 * 17 * 19 ≤ 3 ^ a0 * 5 * 17 ^ a2 * 19 ^ a3 := by
      have hm1 := Nat.mul_le_mul_right 5 h1
      have hm2 := Nat.mul_le_mul hm1 h2
      exact Nat.mul_le_mul hm2 h3
    norm_num at hprod
    dsimp [u2] at hu2_lt
    omega
  have ha2_le : a2 ≤ 3 := by
    by_contra h
    have h1 : 3 ^ 3 ≤ 3 ^ a0 := Nat.pow_le_pow_right (by omega) ha0
    have h2 : 17 ^ 4 ≤ 17 ^ a2 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 19 ≤ 19 ^ a3 := Nat.le_self_pow (by omega) 19
    have hprod : 3 ^ 3 * 5 * 17 ^ 4 * 19 ≤ 3 ^ a0 * 5 * 17 ^ a2 * 19 ^ a3 := by
      have hm1 := Nat.mul_le_mul_right 5 h1
      have hm2 := Nat.mul_le_mul hm1 h2
      exact Nat.mul_le_mul hm2 h3
    norm_num at hprod
    dsimp [u2] at hu2_lt
    omega
  have ha3_le : a3 ≤ 3 := by
    by_contra h
    have h1 : 3 ^ 3 ≤ 3 ^ a0 := Nat.pow_le_pow_right (by omega) ha0
    have h2 : 17 ≤ 17 ^ a2 := Nat.le_self_pow (by omega) 17
    have h3 : 19 ^ 4 ≤ 19 ^ a3 := Nat.pow_le_pow_right (by omega) (by omega)
    have hprod : 3 ^ 3 * 5 * 17 * 19 ^ 4 ≤ 3 ^ a0 * 5 * 17 ^ a2 * 19 ^ a3 := by
      have hm1 := Nat.mul_le_mul_right 5 h1
      have hm2 := Nat.mul_le_mul hm1 h2
      exact Nat.mul_le_mul hm2 h3
    norm_num at hprod
    dsimp [u2] at hu2_lt
    omega
  have hu2_lt' : 3 ^ a0 * 5 * 17 ^ a2 * 19 ^ a3 < 21000000 := by
    simpa [u2] using hu2_lt
  have hu2_def' : geom 3 a0 * 6 * geom 17 a2 * geom 19 a3 <
      2 * (3 ^ a0 * 5 * 17 ^ a2 * 19 ^ a3) := by
    simpa [u2, hsig_u2] using hu2_def
  have h13 := no_small_def_17_19 ha0 ha0_le ha2 ha2_le ha3 ha3_le hu2_lt' hu2_def'
  have hD2_eq : D2 = 2 * (3 ^ a0 * 5 * 17 ^ a2 * 19 ^ a3) -
      geom 3 a0 * 6 * geom 17 a2 * geom 19 a3 := by
    dsimp [D2, u2]
    rw [hsig_u2]
  omega

/- ## Lifting through the last prime when the remaining excess is smaller than `3*(s-1)` -/

lemma case_S2_subset {n u3 s a5 : ℕ}
    (hs : s.Prime) (hs19 : 19 ≤ s) (ha5 : 1 ≤ a5) (hu3_pos : 0 < u3)
    (hn_u3 : n = u3 * s ^ a5) (hsig_n : sigma 1 n = sigma 1 u3 * geom s a5)
    (hsu3_pos : 0 < sigma 1 u3) (hcop_u3_s : Nat.Coprime u3 s)
    (hab : 2 * n < sigma 1 n) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hu3_def : sigma 1 u3 < 2 * u3) (h3_u3 : 3 ∣ u3)
    (h6_sig_u3 : 6 ∣ sigma 1 u3) (h3_E : 3 ∣ sigma 1 n - 2 * n)
    (h9Su3 : 7 * u3 ≤ 9 * (sigma 1 u3 - u3))
    (hcov_u3 : Covers3 u3.properDivisors (sigma 1 u3 - u3))
    (hs_step : sigma 1 u3 - u3 < 3 * (s - 1)) :
    ∃ T ⊆ n.properDivisors, (∑ d ∈ T, d) = sigma 1 n - 2 * n := by
  set D3 := 2 * u3 - sigma 1 u3
  have hD3_pos : 0 < D3 := by omega
  have h6_D3 : 6 ∣ D3 := Nat.dvd_sub (mul_dvd_mul_left 2 h3_u3) h6_sig_u3
  have hD3_s : D3 * s < 2 * u3 := by
    have hbs := geom_pred_lt hs.one_lt a5
    have h1 : sigma 1 n * (s - 1) < sigma 1 u3 * (s ^ a5 * s) := by
      rw [hsig_n, mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hbs hsu3_pos
    have h2 : 2 * n * (s - 1) < sigma 1 n * (s - 1) :=
      Nat.mul_lt_mul_of_pos_right hab (by omega)
    have h3 : (2 * u3 * (s - 1)) * s ^ a5 < (sigma 1 u3 * s) * s ^ a5 := by
      have heq1 : 2 * n * (s - 1) = (2 * u3 * (s - 1)) * s ^ a5 := by rw [hn_u3]; ring
      have heq2 : sigma 1 u3 * (s ^ a5 * s) = (sigma 1 u3 * s) * s ^ a5 := by ring
      linarith only [h1, h2, heq1, heq2]
    have h4 : 2 * u3 * (s - 1) < sigma 1 u3 * s := Nat.lt_of_mul_lt_mul_right h3
    have h5 : sigma 1 u3 + D3 = 2 * u3 := by omega
    set s1 := s - 1
    have hs_eq : s = s1 + 1 := by omega
    rw [hs_eq] at h4 ⊢
    have hmul : (sigma 1 u3 + D3) * (s1 + 1) = 2 * u3 * (s1 + 1) :=
      congrArg (· * (s1 + 1)) h5
    have hexp1 : (sigma 1 u3 + D3) * (s1 + 1) = sigma 1 u3 * (s1 + 1) + D3 * (s1 + 1) := by ring
    have hexp2 : 2 * u3 * (s1 + 1) = 2 * u3 * s1 + 2 * u3 := by ring
    omega
  have hD3_eq6 : D3 = 6 := by
    have h7 : 7 * u3 < 27 * s := by omega
    have h8 : (7 * D3) * u3 < 54 * u3 := by
      calc (7 * D3) * u3 = D3 * (7 * u3) := by ring
        _ < D3 * (27 * s) := Nat.mul_lt_mul_of_pos_left h7 hD3_pos
        _ = 27 * (D3 * s) := by ring
        _ < 27 * (2 * u3) := Nat.mul_lt_mul_of_pos_left hD3_s (by omega)
        _ = 54 * u3 := by ring
    have h9 : 7 * D3 < 54 := Nat.lt_of_mul_lt_mul_right h8
    obtain ⟨k, hk⟩ := h6_D3
    omega
  have hSu3_eq : sigma 1 u3 - u3 = u3 - 6 := by omega
  have h3s_lt : 3 * s < u3 := by
    rw [hD3_eq6] at hD3_s
    omega
  have hE_ub : sigma 1 n - 2 * n + s ≤ sigma 1 u3 :=
    excess_bound_prime_pow hs hu3_pos ha5 hcop_u3_s hn_u3 hab.le hprim
  have hu3_lt_n : u3 < n := by
    rw [hn_u3]
    have hs1 : 1 < s ^ a5 := one_lt_pow₀ hs.one_lt (by omega)
    calc u3 = u3 * 1 := (mul_one u3).symm
      _ < u3 * s ^ a5 := Nat.mul_lt_mul_of_pos_left hs1 hu3_pos
  have hu3_sub_n : u3.properDivisors ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hd1.trans ⟨s ^ a5, hn_u3⟩, lt_trans hd2 hu3_lt_n⟩
  have hu3_mem_n : u3 ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨s ^ a5, hn_u3⟩, hu3_lt_n⟩
  set E := sigma 1 n - 2 * n
  obtain ⟨kE, hkE⟩ := h3_E
  by_cases hE_small : E ≤ u3 - 6
  · obtain ⟨T, hT, hTsum⟩ := hcov_u3.2 kE (by omega)
    exact ⟨T, hT.trans hu3_sub_n, by rw [hTsum, hkE]⟩
  · by_cases hE_ge_u3 : u3 ≤ E
    · have ⟨ku3, hku3⟩ := h3_u3
      have hrem_le : 3 * (kE - ku3) ≤ sigma 1 u3 - u3 := by omega
      obtain ⟨T, hT, hTsum⟩ := hcov_u3.2 (kE - ku3) hrem_le
      have hu3_not : u3 ∉ T := fun hm =>
        (Nat.mem_properDivisors.mp (hT hm)).2.ne rfl
      refine ⟨insert u3 T, Finset.insert_subset hu3_mem_n (hT.trans hu3_sub_n), ?_⟩
      rw [Finset.sum_insert hu3_not, hTsum]
      omega
    · have ⟨ku3, hku3⟩ := h3_u3
      have hE_eq : E = u3 - 3 := by omega
      have hrem_le : 3 * (ku3 - 1 - s) ≤ sigma 1 u3 - u3 := by omega
      obtain ⟨T, hT, hTsum⟩ := hcov_u3.2 (ku3 - 1 - s) hrem_le
      have h3s_not : 3 * s ∉ T := fun hm =>
        not_dvd_of_coprime_dvd hs hcop_u3_s (Nat.mem_properDivisors.mp (hT hm)).1 (dvd_mul_left s 3)
      have h3s_mem_n : 3 * s ∈ n.properDivisors := by
        rw [Nat.mem_properDivisors]
        refine ⟨?_, by omega⟩
        rw [hn_u3]
        exact mul_dvd_mul h3_u3 (dvd_pow_self s (by omega))
      refine ⟨insert (3 * s) T, Finset.insert_subset h3s_mem_n (hT.trans hu3_sub_n), ?_⟩
      rw [Finset.sum_insert h3s_not, hTsum]
      omega

/- ## A crude upper bound for `q` ensuring the coverage lifting step -/

lemma geom_mul_le {p e c d : ℕ} (hp : 1 < p) (hcd : p * c ≤ (p - 1) * d) :
    geom p e * c ≤ p ^ e * d := by
  have h1 := (geom_pred_lt hp e).le
  have h3 : (geom p e * c) * (p - 1) ≤ (p ^ e * d) * (p - 1) := by
    calc (geom p e * c) * (p - 1) = (geom p e * (p - 1)) * c := by ring
      _ ≤ (p ^ e * p) * c := Nat.mul_le_mul_right c h1
      _ = p ^ e * (p * c) := by ring
      _ ≤ p ^ e * ((p - 1) * d) := Nat.mul_le_mul_left _ hcd
      _ = (p ^ e * d) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right h3 (by omega)

lemma q_lt_631 {n p q r s a0 a2 a3 a4 a5 : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp17 : 17 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hn : n = 3 ^ a0 * 5 * p ^ a2 * q ^ a3 * r ^ a4 * s ^ a5)
    (hsig : sigma 1 n =
      geom 3 a0 * 6 * geom p a2 * geom q a3 * geom r a4 * geom s a5)
    (hab : 2 * n < sigma 1 n) : q < 631 := by
  by_contra hq_ge
  push Not at hq_ge
  have hr_ge : 632 ≤ r := by omega
  have hs_ge : 633 ≤ s := by omega
  have b3 : geom 3 a0 * 2 ≤ 3 ^ a0 * 3 :=
    geom_mul_le (p := 3) (e := a0) (c := 2) (d := 3) (by omega) (by decide)
  have bp : geom p a2 * 16 ≤ p ^ a2 * 17 := by
    refine geom_mul_le (p := p) (e := a2) (c := 16) (d := 17) hp.one_lt ?_
    omega
  have hcd630 : ∀ x : ℕ, 631 ≤ x → x * 630 ≤ (x - 1) * 631 := by
    intro x hx
    have hx1 : 1 ≤ x := by omega
    calc x * 630 = ((x - 1) + 1) * 630 := by rw [Nat.sub_add_cancel hx1]
      _ = (x - 1) * 630 + 630 := by ring
      _ ≤ (x - 1) * 630 + (x - 1) := Nat.add_le_add_left (by omega) _
      _ = (x - 1) * 631 := by ring
  have bq : geom q a3 * 630 ≤ q ^ a3 * 631 :=
    geom_mul_le (p := q) (e := a3) (c := 630) (d := 631) hq.one_lt (hcd630 q hq_ge)
  have br : geom r a4 * 630 ≤ r ^ a4 * 631 :=
    geom_mul_le (p := r) (e := a4) (c := 630) (d := 631) hr.one_lt (hcd630 r (by omega))
  have bs : geom s a5 * 630 ≤ s ^ a5 * 631 :=
    geom_mul_le (p := s) (e := a5) (c := 630) (d := 631) hs.one_lt (hcd630 s (by omega))
  have hmul : (geom 3 a0 * 2) * (geom p a2 * 16) * (geom q a3 * 630) *
      (geom r a4 * 630) * (geom s a5 * 630) ≤
      (3 ^ a0 * 3) * (p ^ a2 * 17) * (q ^ a3 * 631) *
      (r ^ a4 * 631) * (s ^ a5 * 631) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b3 bp) bq) br) bs
  set C := 2 * 5 * 16 * 630 * 630 * 630
  set D := 3 * 6 * 17 * 631 * 631 * 631
  have hstep : sigma 1 n * C ≤ n * D := by
    rw [hsig, hn]
    calc geom 3 a0 * 6 * geom p a2 * geom q a3 * geom r a4 * geom s a5 * C
        = 30 * ((geom 3 a0 * 2) * (geom p a2 * 16) * (geom q a3 * 630) *
            (geom r a4 * 630) * (geom s a5 * 630)) := by
          dsimp [C]; ring
      _ ≤ 30 * ((3 ^ a0 * 3) * (p ^ a2 * 17) * (q ^ a3 * 631) *
            (r ^ a4 * 631) * (s ^ a5 * 631)) := Nat.mul_le_mul_left 30 hmul
      _ = 3 ^ a0 * 5 * p ^ a2 * q ^ a3 * r ^ a4 * s ^ a5 * D := by
          dsimp [D]; ring
  have hconst : D ≤ 2 * C := by
    have hcube : 631 ^ 3 ≤ 252000000 := by norm_num
    have hcubelow : 250000000 ≤ 630 ^ 3 := by norm_num
    dsimp [C, D]
    calc 3 * 6 * 17 * 631 * 631 * 631 = 306 * 631 ^ 3 := by ring
      _ ≤ 306 * 252000000 := Nat.mul_le_mul_left 306 hcube
      _ = 77112000000 := by norm_num
      _ ≤ 320 * 250000000 := by norm_num
      _ ≤ 320 * 630 ^ 3 := Nat.mul_le_mul_left 320 hcubelow
      _ = 2 * (2 * 5 * 16 * 630 * 630 * 630) := by ring
  have hle : sigma 1 n * C ≤ (2 * n) * C := by
    calc sigma 1 n * C ≤ n * D := hstep
      _ ≤ n * (2 * C) := Nat.mul_le_mul_left n hconst
      _ = (2 * n) * C := by ring
  have hCpos : 0 < C := by dsimp [C]; omega
  have hfinal := Nat.le_of_mul_le_mul_right hle hCpos
  omega

/- ## Reading the six prime factors off the sorted factorization list -/

lemma sort6_data {n p q r s : ℕ} (hn0 : n ≠ 0)
    (hsort : n.primeFactors.sort = [3, 5, p, q, r, s])
    (ha1 : n.factorization 5 = 1) :
    p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
    5 < p ∧ p < q ∧ q < r ∧ r < s ∧
    1 ≤ n.factorization p ∧ 1 ≤ n.factorization q ∧
    1 ≤ n.factorization r ∧ 1 ≤ n.factorization s ∧
    n = 3 ^ n.factorization 3 * 5 * p ^ n.factorization p *
        q ^ n.factorization q * r ^ n.factorization r * s ^ n.factorization s := by
  let a0 := n.factorization 3
  let ap := n.factorization p
  let aq := n.factorization q
  let ar := n.factorization r
  let as := n.factorization s
  have hpc : primeCoordinates n =
      [(3, a0), (5, 1), (p, ap), (q, aq), (r, ar), (s, as)] := by
    simp [primeCoordinates, hsort, a0, ap, aq, ar, as, ha1]
  have hmem : ∀ x : ℕ × ℕ, x ∈ [(3, a0), (5, 1), (p, ap), (q, aq), (r, ar), (s, as)] →
      x.1.Prime ∧ 0 < x.2 := by
    intro x hx
    exact primeCoordinates_prime_pos (by rw [hpc]; exact hx)
  obtain ⟨hp, _⟩ := hmem (p, ap) (by simp)
  obtain ⟨hq, _⟩ := hmem (q, aq) (by simp)
  obtain ⟨hr, _⟩ := hmem (r, ar) (by simp)
  obtain ⟨hs, _⟩ := hmem (s, as) (by simp)
  obtain ⟨_, hap⟩ := hmem (p, ap) (by simp)
  obtain ⟨_, haq⟩ := hmem (q, aq) (by simp)
  obtain ⟨_, har⟩ := hmem (r, ar) (by simp)
  obtain ⟨_, has⟩ := hmem (s, as) (by simp)
  have hprod := primeCoordinates_prod hn0
  rw [hpc] at hprod
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Nat.pow_one] at hprod
  have hord := primeCoordinates_pairwise n
  rw [hpc] at hord
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hord
  obtain ⟨_, h5p, hpq, hqr, hrs, _⟩ := hord
  have hnass : n = 3 ^ a0 * 5 * p ^ ap * q ^ aq * r ^ ar * s ^ as := by
    rw [← hprod]; ring
  exact ⟨hp, hq, hr, hs, h5p.1, hpq.1, hqr.1, hrs, hap, haq, har, has,
    by simpa [a0, ap, aq, ar, as] using hnass⟩

lemma prime_coprime_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Nat.Coprime p q :=
  hp.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)

/- ## Main proof of `H2` -/

theorem main :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro n p q r s hsize _hodd ha hprim _hnot7 hsort ha0 _ha0le ha1 hp17 hp29
  have hn_pos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    exact absurd ha (by decide)
  have hn0 : n ≠ 0 := hn_pos.ne'
  obtain ⟨hp, hq, hr, hs, _h5p, hpq, hqr, hrs, ha2, ha3, ha4, ha5, hn_eq⟩ :=
    sort6_data hn0 hsort ha1
  set a0 := n.factorization 3
  set a2 := n.factorization p
  set a3 := n.factorization q
  set a4 := n.factorization r
  set a5 := n.factorization s
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hr17 : 17 ≤ r := by omega
  have hs19 : 19 ≤ s := by omega
  have hab : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  set m0 := 3 ^ a0 * 5
  set u2 := m0 * p ^ a2 * q ^ a3
  set u3 := u2 * r ^ a4
  have hm0_pos : 0 < m0 := Nat.mul_pos (pow_pos (by omega) a0) (by omega)
  have hu2_pos : 0 < u2 := Nat.mul_pos (Nat.mul_pos hm0_pos (pow_pos hp.pos a2)) (pow_pos hq.pos a3)
  have hu3_pos : 0 < u3 := Nat.mul_pos hu2_pos (pow_pos hr.pos a4)
  have hn_u3 : n = u3 * s ^ a5 := by rw [hn_eq]
  have hn_u2 : n = u2 * (r ^ a4 * s ^ a5) := by rw [hn_u3]; dsimp [u3]; ring
  have hcop_35 : Nat.Coprime (3 ^ a0) 5 := by
    exact (prime_coprime_of_ne hp3 hp5 (by decide)).pow_left a0
  have hcop_m0_p : Nat.Coprime m0 p := by
    dsimp [m0]
    exact (prime_coprime_of_ne hp3 hp (by omega)).pow_left a0 |>.mul_left
      (prime_coprime_of_ne hp5 hp (by omega))
  have hcop_m0p_q : Nat.Coprime (m0 * p ^ a2) q := by
    dsimp [m0]
    exact (((prime_coprime_of_ne hp3 hq (by omega)).pow_left a0).mul_left
      (prime_coprime_of_ne hp5 hq (by omega))).mul_left
      ((prime_coprime_of_ne hp hq (by omega)).pow_left a2)
  have hcop_u2_r : Nat.Coprime u2 r := by
    dsimp [u2, m0]
    exact ((((prime_coprime_of_ne hp3 hr (by omega)).pow_left a0).mul_left
      (prime_coprime_of_ne hp5 hr (by omega))).mul_left
      ((prime_coprime_of_ne hp hr (by omega)).pow_left a2)).mul_left
      ((prime_coprime_of_ne hq hr (by omega)).pow_left a3)
  have hcop_u3_s : Nat.Coprime u3 s := by
    dsimp [u3, u2, m0]
    exact (((((prime_coprime_of_ne hp3 hs (by omega)).pow_left a0).mul_left
      (prime_coprime_of_ne hp5 hs (by omega))).mul_left
      ((prime_coprime_of_ne hp hs (by omega)).pow_left a2)).mul_left
      ((prime_coprime_of_ne hq hs (by omega)).pow_left a3)).mul_left
      ((prime_coprime_of_ne hr hs (by omega)).pow_left a4)
  have ha0_ge : 3 ≤ a0 := by omega
  have ha2_ge : 1 ≤ a2 := by omega
  have ha3_ge : 1 ≤ a3 := by omega
  have ha4_ge : 1 ≤ a4 := by omega
  have ha5_ge : 1 ≤ a5 := by omega
  have hsig_m0 : sigma 1 m0 = geom 3 a0 * 6 := by
    dsimp [m0]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_35, ← geom_sigma hp3]
    have : sigma 1 5 = 6 := by decide
    rw [this]
  have hsig_u2 : sigma 1 u2 = geom 3 a0 * 6 * geom p a2 * geom q a3 := by
    dsimp [u2]
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop_m0p_q.pow_right a3),
        isMultiplicative_sigma.map_mul_of_coprime (hcop_m0_p.pow_right a2), hsig_m0,
        ← geom_sigma hp, ← geom_sigma hq]
  have hsig_u3 : sigma 1 u3 = sigma 1 u2 * geom r a4 := by
    dsimp [u3]
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop_u2_r.pow_right a4), ← geom_sigma hr]
  have hsig_n : sigma 1 n = sigma 1 u3 * geom s a5 := by
    rw [hn_u3, isMultiplicative_sigma.map_mul_of_coprime (hcop_u3_s.pow_right a5),
      ← geom_sigma hs]
  have hsig_all : sigma 1 n =
      geom 3 a0 * 6 * geom p a2 * geom q a3 * geom r a4 * geom s a5 := by
    rw [hsig_n, hsig_u3, hsig_u2]
  have h6_sig_u2 : 6 ∣ sigma 1 u2 := by
    rw [hsig_u2]
    exact ⟨geom 3 a0 * geom p a2 * geom q a3, by ring⟩
  have h6_sig_u3 : 6 ∣ sigma 1 u3 := by
    rw [hsig_u3]
    exact dvd_mul_of_dvd_left h6_sig_u2 _
  have h6_sig_n : 6 ∣ sigma 1 n := by
    rw [hsig_n]
    exact dvd_mul_of_dvd_left h6_sig_u3 _
  have h3_m0 : 3 ∣ m0 := by
    dsimp [m0]
    exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) 5
  have h3_u2 : 3 ∣ u2 := by
    dsimp [u2]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3_m0 _) _
  have h3_u3 : 3 ∣ u3 := by
    dsimp [u3]
    exact dvd_mul_of_dvd_left h3_u2 _
  have h3_n : 3 ∣ n := by
    rw [hn_u3]
    exact dvd_mul_of_dvd_left h3_u3 _
  have h3_E : 3 ∣ sigma 1 n - 2 * n :=
    Nat.dvd_sub (dvd_trans (by decide : 3 ∣ 6) h6_sig_n) (dvd_mul_of_dvd_right h3_n 2)
  have hE_39 : 39 * (sigma 1 n - 2 * n) < 2 * n := by
    set w := 5 * p ^ a2 * q ^ a3 * r ^ a4 * s ^ a5
    have hw_pos : 0 < w := by
      dsimp [w]
      have := hp.pos
      have := hq.pos
      have := hr.pos
      have := hs.pos
      positivity
    have hcop3w : Nat.Coprime 3 w := by
      dsimp [w]
      have c3p : Nat.Coprime 3 (p ^ a2) :=
        (prime_coprime_of_ne hp3 hp (by omega)).pow_right a2
      have c3q : Nat.Coprime 3 (q ^ a3) :=
        (prime_coprime_of_ne hp3 hq (by omega)).pow_right a3
      have c3r : Nat.Coprime 3 (r ^ a4) :=
        (prime_coprime_of_ne hp3 hr (by omega)).pow_right a4
      have c3s : Nat.Coprime 3 (s ^ a5) :=
        (prime_coprime_of_ne hp3 hs (by omega)).pow_right a5
      have c35 : Nat.Coprime 3 5 := prime_coprime_of_ne hp3 hp5 (by decide)
      exact (((c35.mul_right c3p).mul_right c3q).mul_right c3r).mul_right c3s
    have hn_3w : n = 3 ^ a0 * w := by
      rw [hn_eq]
      dsimp [w]
      ring
    exact excess_lt_two_div_39 ha0_ge hw_pos hcop3w hn_3w hprim
  -- Coverage of multiples of 3 for `m0` and the numerical excess inequality for `u2`
  have hcov0 : Covers3 m0.properDivisors (4 * 3 ^ a0 - 3) := by
    simpa [m0] using covers3_three_pow_five ha0_ge
  have hS0_ge : 105 ≤ 4 * 3 ^ a0 - 3 := by
    have h27 : 27 ≤ 3 ^ a0 := by
      calc 27 = 3 ^ 3 := by decide
        _ ≤ 3 ^ a0 := Nat.pow_le_pow_right (by omega) ha0_ge
    omega
  set S1 := geom p a2 * (4 * 3 ^ a0 - 3)
  set S2 := geom q a3 * S1
  have hS2_le : S2 ≤ sigma 1 u2 - u2 := by
    have hGp : p ^ a2 ≤ geom p a2 := pow_le_geom p a2
    have hGq : q ^ a3 ≤ geom q a3 := pow_le_geom q a3
    have hprod_le : m0 * p ^ a2 * q ^ a3 ≤ m0 * geom p a2 * geom q a3 := by
      have hm := Nat.mul_le_mul_left m0 (Nat.mul_le_mul hGp hGq)
      calc m0 * p ^ a2 * q ^ a3 = m0 * (p ^ a2 * q ^ a3) := by ring
        _ ≤ m0 * (geom p a2 * geom q a3) := hm
        _ = m0 * geom p a2 * geom q a3 := by ring
    have hm0_sum : geom 3 a0 * 6 = (4 * 3 ^ a0 - 3) + m0 := by
      rw [← hsig_m0, sigma_one_apply]
      have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m0)
      have hc := hcov0.1
      omega
    have hsig_split : sigma 1 u2 = S2 + m0 * geom p a2 * geom q a3 := by
      rw [hsig_u2]
      dsimp [S2, S1]
      rw [hm0_sum]
      ring
    omega
  have h9S2 : 7 * u2 ≤ 9 * S2 := by
    have h3a_ge : 27 ≤ 3 ^ a0 := by
      calc 27 = 3 ^ 3 := by decide
        _ ≤ 3 ^ a0 := Nat.pow_le_pow_right (by omega) ha0_ge
    have h79_0 : 7 * m0 ≤ 9 * (4 * 3 ^ a0 - 3) := by
      dsimp [m0]
      omega
    have hpp := pow_le_geom p a2
    have hpq' := pow_le_geom q a3
    dsimp [u2, S2, S1]
    calc 7 * (m0 * p ^ a2 * q ^ a3)
        = (7 * m0) * p ^ a2 * q ^ a3 := by ring
      _ ≤ (9 * (4 * 3 ^ a0 - 3)) * geom p a2 * geom q a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul h79_0 hpp) hpq'
      _ = 9 * (geom q a3 * (geom p a2 * (4 * 3 ^ a0 - 3))) := by ring
  have h9Su2 : 7 * u2 ≤ 9 * (sigma 1 u2 - u2) := by omega
  have hu2_def : sigma 1 u2 < 2 * u2 := by
    have hdvd : u2 ∣ n := ⟨r ^ a4 * s ^ a5, hn_u2⟩
    have hlt : u2 < n := by
      rw [hn_u2]
      have h1 : 1 < r ^ a4 * s ^ a5 := by
        have hr1 : 1 < r ^ a4 := one_lt_pow₀ hr.one_lt (by omega)
        have hs1 : 1 ≤ s ^ a5 := Nat.one_le_pow a5 s hs.pos
        calc 1 < r ^ a4 := hr1
          _ = r ^ a4 * 1 := (mul_one _).symm
          _ ≤ r ^ a4 * s ^ a5 := Nat.mul_le_mul_left _ hs1
      calc u2 = u2 * 1 := (mul_one u2).symm
        _ < u2 * (r ^ a4 * s ^ a5) := Nat.mul_lt_mul_of_pos_left h1 hu2_pos
    exact deficient_sigma_lt (hprim u2 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  have hu3_def : sigma 1 u3 < 2 * u3 := by
    have hdvd : u3 ∣ n := ⟨s ^ a5, hn_u3⟩
    have hlt : u3 < n := by
      rw [hn_u3]
      have hs1 : 1 < s ^ a5 := one_lt_pow₀ hs.one_lt (by omega)
      calc u3 = u3 * 1 := (mul_one u3).symm
        _ < u3 * s ^ a5 := Nat.mul_lt_mul_of_pos_left hs1 hu3_pos
    exact deficient_sigma_lt (hprim u3 (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  -- The crude bound `q < 631` needed to lift the modular coverage
  have hq631 : q < 631 :=
    q_lt_631 hp hq hr hs hp17 hpq hqr hrs hn_eq hsig_all hab
  have hfree0_p : ∀ x ∈ m0.properDivisors, ¬ p ∣ x := fun x hx =>
    not_dvd_of_coprime_dvd hp hcop_m0_p (Nat.mem_properDivisors.mp hx).1
  set E1 := liftPow m0.properDivisors p a2
  have hcov1 : Covers3 E1 S1 := by
    simpa [E1, S1] using
      covers3_lift hp.one_lt hcov0 (by
        have h1 : 3 ∣ 4 * 3 ^ a0 := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 4
        exact Nat.dvd_sub h1 (dvd_refl 3)) hfree0_p
        (by omega) a2
  have hS1_3 : 3 ∣ S1 := by
    dsimp [S1]
    exact dvd_mul_of_dvd_right (by
      have h1 : 3 ∣ 4 * 3 ^ a0 := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 4
      exact Nat.dvd_sub h1 (dvd_refl 3)) _
  have hS1_ge : 1890 ≤ S1 := by
    have hge : 18 ≤ geom p a2 := by
      have h1 : geom p 1 = 1 + p := by simp [geom]
      have h2 : geom p 1 ≤ geom p a2 := geom_mono (by omega)
      omega
    have hm := Nat.mul_le_mul hge hS0_ge
    dsimp [S1]
    omega
  have hE1_sub : E1 ⊆ (m0 * p ^ a2).properDivisors :=
    liftPow_subset_properDivisors hp.pos (Finset.Subset.refl _)
  have hfree1_q : ∀ x ∈ E1, ¬ q ∣ x := fun x hx =>
    not_dvd_of_coprime_dvd hq hcop_m0p_q (Nat.mem_properDivisors.mp (hE1_sub hx)).1
  set E2 := liftPow E1 q a3
  have hcov2 : Covers3 E2 S2 := by
    simpa [E2, S2] using
      covers3_lift hq.one_lt hcov1 hS1_3 hfree1_q (by omega) a3
  have hE2_sub : E2 ⊆ u2.properDivisors :=
    liftPow_subset_properDivisors hq.pos hE1_sub
  have hcov_u2 : Covers3 u2.properDivisors (sigma 1 u2 - u2) := by
    refine covers3_fill hE2_sub hcov2 ?_
    intro d hd
    rw [Finset.mem_sdiff] at hd
    obtain ⟨hd_prop, hd_not⟩ := hd
    obtain ⟨hd_dvd, hd_lt⟩ := Nat.mem_properDivisors.mp hd_prop
    obtain ⟨x1, y2, hx1, hy2, rfl⟩ := Nat.dvd_mul.mp hd_dvd
    obtain ⟨x0, y1, hx0, hy1, rfl⟩ := Nat.dvd_mul.mp hx1
    obtain ⟨j1, hj1, rfl⟩ := (Nat.dvd_prime_pow hp).mp hy1
    obtain ⟨j2, hj2, rfl⟩ := (Nat.dvd_prime_pow hq).mp hy2
    have hx0_eq : x0 = m0 := by
      by_contra hne
      have hx0_lt : x0 < m0 := lt_of_le_of_ne (Nat.le_of_dvd hm0_pos hx0) hne
      have hx0_mem : x0 ∈ m0.properDivisors := Nat.mem_properDivisors.mpr ⟨hx0, hx0_lt⟩
      have hmem1 : p ^ j1 * x0 ∈ E1 := mem_liftPow.mpr ⟨j1, hj1, x0, hx0_mem, rfl⟩
      have hmem2 : q ^ j2 * (p ^ j1 * x0) ∈ E2 := mem_liftPow.mpr ⟨j2, hj2, _, hmem1, rfl⟩
      have heq : x0 * p ^ j1 * q ^ j2 = q ^ j2 * (p ^ j1 * x0) := by ring
      exact hd_not (heq ▸ hmem2)
    subst hx0_eq
    refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3_m0 _) _, ?_⟩
    have hlt_pq : p ^ j1 * q ^ j2 < p ^ a2 * q ^ a3 := by
      have hmul : m0 * (p ^ j1 * q ^ j2) < m0 * (p ^ a2 * q ^ a3) := by
        dsimp [u2] at hd_lt
        rw [← mul_assoc, ← mul_assoc]
        exact hd_lt
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h17_dvd : 17 * (p ^ j1 * q ^ j2) ≤ p ^ a2 * q ^ a3 := by
      by_cases h1 : j1 < a2
      · have hpj : p ^ j1 * p ≤ p ^ a2 := by
          rw [← pow_succ]; exact Nat.pow_le_pow_right hp.pos h1
        have hqj : q ^ j2 ≤ q ^ a3 := Nat.pow_le_pow_right hq.pos hj2
        calc 17 * (p ^ j1 * q ^ j2) ≤ p * (p ^ j1 * q ^ j2) := Nat.mul_le_mul_right _ hp17
          _ = (p ^ j1 * p) * q ^ j2 := by ring
          _ ≤ p ^ a2 * q ^ a3 := Nat.mul_le_mul hpj hqj
      · have hj2_lt : j2 < a3 := by
          have hj1_eq : j1 = a2 := by omega
          subst hj1_eq
          by_contra h2
          have hj2_eq : j2 = a3 := by omega
          subst hj2_eq
          omega
        have hpj : p ^ j1 ≤ p ^ a2 := Nat.pow_le_pow_right hp.pos (by omega)
        have hqj : q ^ j2 * q ≤ q ^ a3 := by
          rw [← pow_succ]; exact Nat.pow_le_pow_right hq.pos hj2_lt
        calc 17 * (p ^ j1 * q ^ j2) ≤ q * (p ^ j1 * q ^ j2) := Nat.mul_le_mul_right _ (by omega)
          _ = p ^ j1 * (q ^ j2 * q) := by ring
          _ ≤ p ^ a2 * q ^ a3 := Nat.mul_le_mul hpj hqj
    have h17d : 17 * (m0 * p ^ j1 * q ^ j2) ≤ u2 := by
      dsimp [u2]
      calc 17 * (m0 * p ^ j1 * q ^ j2) = m0 * (17 * (p ^ j1 * q ^ j2)) := by ring
        _ ≤ m0 * (p ^ a2 * q ^ a3) := Nat.mul_le_mul_left m0 h17_dvd
        _ = m0 * p ^ a2 * q ^ a3 := by ring
    omega
  have hsig_n_u2 : sigma 1 n = sigma 1 u2 * geom r a4 * geom s a5 := by
    rw [hsig_n, hsig_u3]
  -- Eliminate the case that `u2` has small excess
  have hr_step : 3 * (r - 1) ≤ sigma 1 u2 - u2 :=
    r_step hp hq hr hs hp17 hp29 hpq hrs ha0_ge ha2_ge ha3_ge ha4_ge ha5_ge
      hsize hab hn_u2 hsig_u2 hsig_n_u2 h3_u2 h6_sig_u2 hu2_def h9Su2
  -- Lift `u2.properDivisors` through `r^a4` and fill to `u3.properDivisors`
  have hSu2_3 : 3 ∣ sigma 1 u2 - u2 :=
    Nat.dvd_sub (dvd_trans (by decide : 3 ∣ 6) h6_sig_u2) h3_u2
  have hfree2_r : ∀ x ∈ u2.properDivisors, ¬ r ∣ x := fun x hx =>
    not_dvd_of_coprime_dvd hr hcop_u2_r (Nat.mem_properDivisors.mp hx).1
  set E3 := liftPow u2.properDivisors r a4
  set S3 := geom r a4 * (sigma 1 u2 - u2)
  have hcov3 : Covers3 E3 S3 := by
    simpa [E3, S3] using
      covers3_lift hr.one_lt hcov_u2 hSu2_3 hfree2_r hr_step a4
  have hE3_sub : E3 ⊆ u3.properDivisors :=
    liftPow_subset_properDivisors hr.pos (Finset.Subset.refl _)
  have h9S3 : 7 * u3 ≤ 9 * S3 := by
    have hpr := pow_le_geom r a4
    dsimp [u3, S3]
    calc 7 * (u2 * r ^ a4) = (7 * u2) * r ^ a4 := by ring
      _ ≤ (9 * (sigma 1 u2 - u2)) * geom r a4 := Nat.mul_le_mul h9Su2 hpr
      _ = 9 * (geom r a4 * (sigma 1 u2 - u2)) := by ring
  have hcov_u3 : Covers3 u3.properDivisors (sigma 1 u3 - u3) := by
    refine covers3_fill hE3_sub hcov3 ?_
    intro d hd
    rw [Finset.mem_sdiff] at hd
    obtain ⟨hd_prop, hd_not⟩ := hd
    obtain ⟨hd_dvd, hd_lt⟩ := Nat.mem_properDivisors.mp hd_prop
    obtain ⟨x2, y3, hx2, hy3, rfl⟩ := Nat.dvd_mul.mp hd_dvd
    obtain ⟨j3, hj3, rfl⟩ := (Nat.dvd_prime_pow hr).mp hy3
    have hx2_eq : x2 = u2 := by
      by_contra hne
      have hx2_lt : x2 < u2 := lt_of_le_of_ne (Nat.le_of_dvd hu2_pos hx2) hne
      have hx2_mem : x2 ∈ u2.properDivisors := Nat.mem_properDivisors.mpr ⟨hx2, hx2_lt⟩
      have hmem3 : r ^ j3 * x2 ∈ E3 := mem_liftPow.mpr ⟨j3, hj3, x2, hx2_mem, rfl⟩
      rw [mul_comm] at hmem3
      exact hd_not hmem3
    subst hx2_eq
    refine ⟨dvd_mul_of_dvd_left h3_u2 _, ?_⟩
    have hj3_lt : j3 < a4 := by
      by_contra h
      have heq : j3 = a4 := by omega
      subst heq
      dsimp [u3] at hd_lt
      omega
    have hrj : r ^ j3 * r ≤ r ^ a4 := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right hr.pos hj3_lt
    have h17d : 17 * (u2 * r ^ j3) ≤ u3 := by
      dsimp [u3]
      calc 17 * (u2 * r ^ j3) ≤ r * (u2 * r ^ j3) := Nat.mul_le_mul_right _ hr17
        _ = u2 * (r ^ j3 * r) := by ring
        _ ≤ u2 * r ^ a4 := Nat.mul_le_mul_left u2 hrj
    have h9S3' : 7 * u3 ≤ 9 * S3 := h9S3
    omega
  have h9Su3 : 7 * u3 ≤ 9 * (sigma 1 u3 - u3) := by
    have hle : S3 ≤ sigma 1 u3 - u3 := by
      rw [← hcov3.1, ← hcov_u3.1]
      exact Finset.sum_le_sum_of_subset hE3_sub
    omega
  -- Split on whether the excess of `u3` still pays for lifting through `s`
  refine pseudoperfect_of_excess_subset hn_pos ha ?_
  by_cases hs_step : 3 * (s - 1) ≤ sigma 1 u3 - u3
  · have hSu3_3 : 3 ∣ sigma 1 u3 - u3 :=
      Nat.dvd_sub (dvd_trans (by decide : 3 ∣ 6) h6_sig_u3) h3_u3
    have hfree3_s : ∀ x ∈ u3.properDivisors, ¬ s ∣ x := fun x hx =>
      not_dvd_of_coprime_dvd hs hcop_u3_s (Nat.mem_properDivisors.mp hx).1
    set E4 := liftPow u3.properDivisors s a5
    set S4 := geom s a5 * (sigma 1 u3 - u3)
    have hcov4 : Covers3 E4 S4 := by
      simpa [E4, S4] using
        covers3_lift hs.one_lt hcov_u3 hSu3_3 hfree3_s hs_step a5
    have hE4_sub : E4 ⊆ n.properDivisors := by
      rw [hn_u3]
      exact liftPow_subset_properDivisors hs.pos (Finset.Subset.refl _)
    have h9S4 : 7 * n ≤ 9 * S4 := by
      have hps := pow_le_geom s a5
      rw [hn_u3]
      dsimp [S4]
      calc 7 * (u3 * s ^ a5) = (7 * u3) * s ^ a5 := by ring
        _ ≤ (9 * (sigma 1 u3 - u3)) * geom s a5 := Nat.mul_le_mul h9Su3 hps
        _ = 9 * (geom s a5 * (sigma 1 u3 - u3)) := by ring
    obtain ⟨kE, hkE⟩ := h3_E
    have hE_le : 3 * kE ≤ S4 := by omega
    obtain ⟨T, hT, hTsum⟩ := hcov4.2 kE hE_le
    exact ⟨T, hT.trans hE4_sub, by rw [hTsum, hkE]⟩
  · push Not at hs_step
    have hsu3_pos : 0 < sigma 1 u3 := by
      rw [hsig_u3, hsig_u2]
      have := geom_pos 3 a0
      have := geom_pos p a2
      have := geom_pos q a3
      have := geom_pos r a4
      positivity
    exact case_S2_subset hs hs19 ha5_ge hu3_pos hn_u3 hsig_n hsu3_pos hcop_u3_s hab hprim
      hu3_def h3_u3 h6_sig_u3 h3_E h9Su3 hcov_u3 hs_step

end OMA.OddWeirdH2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1_H3_R1.H2 :=
  OMA.OddWeirdH2.main
