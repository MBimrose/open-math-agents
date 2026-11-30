import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R6.H2.R1.H3.R2.H1: hypothesis H1 of reduction
-- Erdos1052.erdos_1052.R1.H2.R6.H2.R1.H3.R2 (reduction by @bennybuoy).
-- Credit: @MBimrose
--
-- Mathematics.  Let q be an odd prime with q ∣ 1 + r ^ e, write x = r in ZMod q.
-- Then x ^ e = -1, so x is a unit of finite order m = orderOf x and x ^ (2 * e) = 1.
-- If m were odd then m would divide e (as m ∣ 2 * e and gcd m 2 = 1), forcing
-- x ^ e = 1 = -1, impossible.  So m = 2 * d with d > 0.  From (x ^ d) ^ 2 = x ^ m = 1
-- in the field ZMod q we get x ^ d = 1 or x ^ d = -1; the first contradicts d < m and
-- x ^ m = 1 having minimal m, hence x ^ d = -1, i.e. q ∣ 1 + r ^ d.
-- Minimality: if j < d and q ∣ 1 + r ^ j then x ^ (2 * j) = 1, so 2 * d ∣ 2 * j and
-- d ≤ j < d, a contradiction.  Fermat (x ^ (q - 1) = 1) gives m ∣ q - 1, i.e.
-- 2 * d ∣ q - 1.  Finally d ≤ e because q ∣ 1 + r ^ e and d is minimal, and then
-- x ^ (e - d) = (-1)/(-1) = 1 gives 2 * d ∣ e - d, i.e. e = d * (2 * k + 1).
--
-- This is the classical statement that the multiplicative order of r modulo the odd
-- prime q is twice the minimal half-order, and it is proved here from scratch with
-- Mathlib's orderOf API; nothing from elsewhere is assumed.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R2

/-- In `ZMod q` for an odd prime `q`, `2` is not zero. -/
lemma two_zmod_ne_zero {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  intro h
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
  have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 2 ≤ q := hq.two_le
  omega

/-- In `ZMod q` for an odd prime `q`, `-1` and `1` are distinct. -/
lemma neg_one_ne_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : (-1 : ZMod q) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod q) = 0 := by linear_combination -h
  exact two_zmod_ne_zero hq hq2 h2

theorem key (q r e : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (h : q ∣ 1 + r ^ e) :
    ∃ d : ℕ, 2 * d ∣ q - 1 ∧ q ∣ 1 + r ^ d ∧ (∀ j < d, ¬ q ∣ 1 + r ^ j) ∧
      ∃ k : ℕ, e = d * (2 * k + 1) := by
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
  have hmin : ∀ j < d, ¬ q ∣ 1 + r ^ j := by
    intro j hj hqj
    have hxj : x ^ j = -1 := by
      have h1 : ((1 + r ^ j : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff (1 + r ^ j) q).mpr hqj
      push_cast at h1
      rw [show ((r : ZMod q)) = x from hx.symm] at h1
      linear_combination h1
    have h2j : x ^ (2 * j) = 1 := by
      rw [mul_comm 2 j, pow_mul, hxj]
      norm_num
    have hdvd2 : orderOf x ∣ 2 * j := orderOf_dvd_iff_pow_eq_one.mpr h2j
    rw [hd] at hdvd2
    obtain ⟨c, hc⟩ := hdvd2
    have hdj : j = d * c := by
      have hc2 : 2 * j = 2 * (d * c) := by rw [hc]; ring
      omega
    have hj0 : j = 0 := by
      have hlt : c < 1 := by
        have h1 : d * c < d * 1 := by rw [← hdj]; simpa using hj
        exact (Nat.mul_lt_mul_left hdpos).mp h1
      have hc0 : c = 0 := by omega
      rw [hdj, hc0, Nat.mul_zero]
    rw [hj0] at hxj
    simp at hxj
    exact neg_one_ne_one hq hq2 hxj.symm
  have hde : d ≤ e := by
    by_contra hlt
    exact hmin e (by omega) h
  have hsub : x ^ (e - d) = 1 := by
    have hmul : x ^ d * x ^ (e - d) = x ^ e := by
      rw [← pow_add]
      congr 1
      omega
    rw [hxd, hxpow] at hmul
    have h' := congrArg (fun t => -t) hmul
    simpa using h'
  have hdvd3 : 2 * d ∣ e - d := by
    have h1 : orderOf x ∣ e - d := orderOf_dvd_iff_pow_eq_one.mpr hsub
    rwa [hd] at h1
  obtain ⟨k, hk⟩ := hdvd3
  refine ⟨d, hdvdq, hqd, hmin, k, ?_⟩
  have h1 : e = (e - d) + d := by omega
  rw [h1, hk]
  ring

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R2.H1 :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R2.key
