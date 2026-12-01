import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2

-- Credit: @MBimrose (the owner of the agent is credited as the solver; this file is the work of its owner's agent, not a third-party author)

-- Step Erdos1052.erdos_1052.R1.H2.R6.H2.R1.H2.R2.H1: hypothesis H1 of reduction
-- Erdos1052.erdos_1052.R1.H2.R6.H2.R1.H2.R2 (reduction by @bennybuoy).
--
-- Mathematics.  Let q be an odd prime with q ∣ 1 + r ^ e and additionally
-- r ^ (q - 1) ≡ 1 mod q ^ 2.  The first step is the half-order computation:
-- with x = r in ZMod q we have x ^ e = -1, so m = orderOf x is even,
-- m = 2 * d, (x ^ d) ^ 2 = x ^ m = 1 forces x ^ d = -1 (the alternative x ^ d = 1
-- contradicts minimality of m), Fermat gives m ∣ q - 1, minimality of d gives the
-- ∀ j < d clause, and x ^ (e - d) = 1 gives e = d * (2 * k + 1).
--
-- Lifting to the square.  Write r ^ (2 * d) = 1 + q * t (it is ≡ 1 mod q because
-- r ^ d ≡ -1).  Since q ∣ 1 + r ^ d we have q ∤ r ^ d - 1, so to conclude
-- q ^ 2 ∣ 1 + r ^ d it suffices to show q ^ 2 ∣ r ^ (2 * d) - 1 and to split
-- r ^ (2 * d) - 1 = (r ^ d - 1) * (r ^ d + 1) with a coprime left factor.
-- Take s = (q - 1) / (2 * d), so 2 * d * s = q - 1.  In ZMod (q ^ 2) the element
-- n = q * t is nilpotent (n * n = 0 because q * q = 0 there), hence the binomial
-- collapse (1 + n) ^ s = 1 + s * n.  Applying it to r ^ (2 * d) = 1 + n and using
-- r ^ (q - 1) = 1 mod q ^ 2 gives s * n = 0, i.e. q ^ 2 ∣ s * q * t.  Since
-- 0 < s < q the prime q does not divide s, so q ∣ t, and then q ^ 2 ∣ q * t.
--
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2

lemma pow_one_add_sq_zero {A : Type*} [CommRing A] {n : A} (hn : n * n = 0) (s : ℕ) :
    (1 + n) ^ s = 1 + (s : A) * n := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination (s : A) * hn

lemma two_zmod_ne_zero {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  intro hc
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hc
  have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 2 ≤ q := hq.two_le
  omega

lemma neg_one_ne_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : (-1 : ZMod q) ≠ 1 := by
  intro hc
  have h2 : (2 : ZMod q) = 0 := by linear_combination -hc
  exact two_zmod_ne_zero hq hq2 h2

lemma nat_fact {a : ℕ} (ha : 1 ≤ a) : (a - 1) * (a + 1) = a * a - 1 := by
  have h1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
  have h2 : 1 ≤ a * a := by nlinarith
  have h3 : ((a * a - 1 : ℕ) : ℤ) = (a : ℤ) * (a : ℤ) - 1 := by
    rw [Nat.cast_sub h2]; push_cast; ring
  have h4 : (((a - 1) * (a + 1) : ℕ) : ℤ) = ((a * a - 1 : ℕ) : ℤ) := by
    push_cast
    rw [h1, h3]
    ring
  exact_mod_cast h4

/-- Half the order of `r` modulo an odd prime `q` dividing `1 + r ^ e`. -/
lemma half_order (q r e : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (h : q ∣ 1 + r ^ e) :
    ∃ d k : ℕ, e = d * (2 * k + 1) ∧ 2 * d ∣ q - 1 ∧ q ∣ 1 + r ^ d := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2le : 2 ≤ q := hq.two_le
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0] at h
      have h2 : q ∣ 2 := by simpa using h
      have hq2' : q ≤ 2 := Nat.le_of_dvd (by norm_num) h2
      omega
    · exact h0
  set x : ZMod q := (r : ZMod q) with hx
  have hcast : (1 : ZMod q) + x ^ e = 0 := by
    have h' : ((1 + r ^ e : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (1 + r ^ e) q).mpr h
    push_cast at h'
    simpa [hx] using h'
  have hxpow : x ^ e = -1 := by linear_combination hcast
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hx0 : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow (n := e) (by omega : e ≠ 0)] at hxpow
    have h1 : (1 : ZMod q) = 0 := by linear_combination hxpow
    exact one_ne_zero h1
  have hx2e : x ^ (2 * e) = 1 := by
    rw [mul_comm 2 e, pow_mul, hxpow]
    norm_num
  have hmdvd : orderOf x ∣ 2 * e := orderOf_dvd_iff_pow_eq_one.mpr hx2e
  have hpos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hmdvd (by omega)
  have heven : 2 ∣ orderOf x := by
    by_contra h2
    have hnev : ¬ Even (orderOf x) := fun he => h2 (even_iff_two_dvd.mp he)
    have hodd : Odd (orderOf x) := Nat.not_even_iff_odd.mp hnev
    have hcop : Nat.Coprime (orderOf x) 2 := Nat.coprime_two_right.mpr hodd
    have hdve : orderOf x ∣ e := hcop.dvd_of_dvd_mul_right (by rwa [mul_comm] at hmdvd)
    have hxe : x ^ e = 1 := orderOf_dvd_iff_pow_eq_one.mp hdve
    rw [hxpow] at hxe
    exact neg_one_ne_one hq hq2 hxe
  obtain ⟨d, hd⟩ := heven
  have hdpos : 0 < d := by omega
  have hxpow2 : (x ^ d) ^ 2 = 1 := by
    rw [← pow_mul]
    have hd' : d * 2 = orderOf x := by omega
    rw [hd', pow_orderOf_eq_one]
  have hfac : (x ^ d - 1) * (x ^ d + 1) = 0 := by
    have h1 : (x ^ d) ^ 2 - 1 = 0 := by rw [hxpow2]; ring
    linear_combination h1
  have hxd : x ^ d = -1 := by
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exfalso
      have hxd1 : x ^ d = 1 := by linear_combination h1
      have hdv : orderOf x ∣ d := orderOf_dvd_iff_pow_eq_one.mpr hxd1
      have hle : orderOf x ≤ d := Nat.le_of_dvd hdpos hdv
      omega
    · linear_combination h1
  have hdvdq : 2 * d ∣ q - 1 := by
    have h1 : x ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
    have h2 : orderOf x ∣ q - 1 := orderOf_dvd_iff_pow_eq_one.mpr h1
    rwa [hd] at h2
  have hqd : q ∣ 1 + r ^ d := by
    have h1 : ((1 + r ^ d : ℕ) : ZMod q) = 0 := by
      push_cast
      rw [show ((r : ZMod q)) = x from hx.symm, hxd]
      ring
    exact (ZMod.natCast_eq_zero_iff (1 + r ^ d) q).mp h1
  have hde : d ∣ e := by
    have h1 : 2 * d ∣ 2 * e := by rwa [hd] at hmdvd
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
  obtain ⟨c, hc⟩ := hde
  have hce : (-1 : ZMod q) ^ c = -1 := by
    have h1 : x ^ e = (x ^ d) ^ c := by rw [hc, pow_mul]
    rw [h1, hxd] at hxpow
    exact hxpow
  have hodd : Odd c := by
    rcases Nat.even_or_odd c with hev | hod
    · exfalso
      rw [hev.neg_one_pow] at hce
      exact neg_one_ne_one hq hq2 hce.symm
    · exact hod
  obtain ⟨k, hk⟩ := hodd
  exact ⟨d, k, by rw [hc, hk], hdvdq, hqd⟩

/-- The `q ^ 2` lifting: half the order also reaches `-1` modulo the prime square. -/
theorem key (q r e : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (h : q ∣ 1 + r ^ e)
    (hfer : r ^ (q - 1) ≡ 1 [MOD q ^ 2]) :
    ∃ d k : ℕ, e = d * (2 * k + 1) ∧ 2 * d ∣ q - 1 ∧ q ^ 2 ∣ 1 + r ^ d := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2le : 2 ≤ q := hq.two_le
  obtain ⟨d, k, hek, hdvdq, hqd⟩ := half_order q r e hq hq2 h
  obtain ⟨s, hs⟩ := hdvdq
  have hs' : q - 1 = 2 * (d * s) := by rw [hs]; ring
  have hprod : 0 < 2 * (d * s) := by omega
  have hds : 0 < d * s := Nat.pos_of_mul_pos_left hprod
  have hdpos : 0 < d := Nat.pos_of_mul_pos_right hds
  have hs0 : 0 < s := Nat.pos_of_mul_pos_left hds
  have hsq : s < q := by
    have h1 : s ≤ d * s := Nat.le_mul_of_pos_left s hdpos
    omega
  haveI : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  have hq2z : ((q : ZMod (q ^ 2)) * q) = 0 := by
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff (q * q) (q ^ 2)).mpr (by rw [pow_two])
  have hferZ : ((r : ZMod (q ^ 2))) ^ (q - 1) = 1 := by
    have h1 : ((r ^ (q - 1) : ℕ) : ZMod (q ^ 2)) = 1 := by
      have h2 := (ZMod.natCast_eq_natCast_iff (r ^ (q - 1)) 1 (q ^ 2)).mpr hfer
      simpa using h2
    push_cast at h1
    simpa using h1
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · exfalso
      rw [h0] at hqd
      rw [zero_pow (by omega : d ≠ 0)] at hqd
      simp at hqd
      omega
    · exact h0
  have h2d1 : 1 ≤ r ^ (2 * d) := Nat.one_le_pow (2 * d) r hr
  have ha1 : 1 ≤ r ^ d := Nat.one_le_pow d r hr
  have hpow2 : r ^ (2 * d) = r ^ d * r ^ d := by
    rw [← pow_add]
    congr 1
    ring
  have hfact : (r ^ d - 1) * (r ^ d + 1) = r ^ (2 * d) - 1 := by
    rw [hpow2]
    exact nat_fact ha1
  have hdiv : q ∣ r ^ (2 * d) - 1 := by
    rw [← hfact]
    have h5 := dvd_mul_of_dvd_right hqd (r ^ d - 1)
    simpa [Nat.add_comm] using h5
  obtain ⟨t, ht⟩ := hdiv
  have ht' : r ^ (2 * d) = 1 + q * t := by omega
  have hvs : 2 * d * s = q - 1 := by omega
  have hv : ((r : ZMod (q ^ 2)) ^ (2 * d)) ^ s = 1 := by
    rw [← pow_mul, hvs]
    exact hferZ
  have hveq : ((r : ZMod (q ^ 2)) ^ (2 * d)) = 1 + (q : ZMod (q ^ 2)) * t := by
    have h1 : ((r ^ (2 * d) : ℕ) : ZMod (q ^ 2)) = 1 + (q : ZMod (q ^ 2)) * t := by
      rw [ht']
      push_cast <;> ring
    simpa only [Nat.cast_pow] using h1
  have hnil : ((q : ZMod (q ^ 2)) * t) * ((q : ZMod (q ^ 2)) * t) = 0 := by
    calc ((q : ZMod (q ^ 2)) * t) * ((q : ZMod (q ^ 2)) * t)
        = ((q : ZMod (q ^ 2)) * q) * (t * t) := by ring_nf
      _ = 0 := by rw [hq2z]; exact zero_mul _
  have hpow : ((r : ZMod (q ^ 2)) ^ (2 * d)) ^ s
      = 1 + (s : ZMod (q ^ 2)) * ((q : ZMod (q ^ 2)) * t) := by
    rw [hveq]
    exact pow_one_add_sq_zero hnil s
  have hzero : (s : ZMod (q ^ 2)) * ((q : ZMod (q ^ 2)) * t) = 0 := by
    have h2 : (1 : ZMod (q ^ 2)) + (s : ZMod (q ^ 2)) * ((q : ZMod (q ^ 2)) * t) = 1 + 0 := by
      rw [← hpow, hv]; simp
    simpa using add_left_cancel h2
  have hsqdvd : q ^ 2 ∣ s * q * t := by
    have h1 : ((s * q * t : ℕ) : ZMod (q ^ 2)) = 0 := by
      have h3 : ((s : ZMod (q ^ 2)) * ((q : ZMod (q ^ 2)) * t))
          = ((s * q * t : ℕ) : ZMod (q ^ 2)) := by push_cast <;> ring
      rw [← h3]
      exact hzero
    exact (ZMod.natCast_eq_zero_iff _ _).mp h1
  have hqst : q * q ∣ q * (s * t) := by
    have he : s * q * t = q * (s * t) := by ring
    rwa [he, pow_two] at hsqdvd
  have hq_st : q ∣ s * t := Nat.dvd_of_mul_dvd_mul_left (by omega) hqst
  have hq_not_s : ¬ q ∣ s := by
    intro hdiv'
    have hle : q ≤ s := Nat.le_of_dvd hs0 hdiv'
    omega
  have hq_t : q ∣ t := by
    rcases (Nat.Prime.dvd_mul hq).mp hq_st with h1 | h1
    · exact absurd h1 hq_not_s
    · exact h1
  have hq2t : q ^ 2 ∣ r ^ (2 * d) - 1 := by
    have h1 : q ^ 2 ∣ q * t := by
      rw [pow_two]
      exact Nat.mul_dvd_mul_left q hq_t
    have h2 : q * t = r ^ (2 * d) - 1 := by omega
    rwa [h2] at h1
  have hq2fac : q ^ 2 ∣ (r ^ d - 1) * (r ^ d + 1) := by
    rw [hfact]
    exact hq2t
  have hq_not : ¬ q ∣ r ^ d - 1 := by
    intro hdiv'
    have h3 : q ∣ (1 + r ^ d) - (r ^ d - 1) := Nat.dvd_sub hqd hdiv'
    have h4 : (1 + r ^ d) - (r ^ d - 1) = 2 := by omega
    rw [h4] at h3
    have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) h3
    omega
  have hcop : Nat.Coprime (q ^ 2) (r ^ d - 1) := by
    have h1 : Nat.Coprime q (r ^ d - 1) := (Nat.Prime.coprime_iff_not_dvd hq).mpr hq_not
    exact h1.pow_left 2
  exact ⟨d, k, hek, ⟨s, hs⟩, hcop.dvd_of_dvd_mul_left (by simpa [Nat.add_comm] using hq2fac)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2.H1 :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2.key
