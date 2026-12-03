import OMAReductions.R_Erdos1094_erdos_1094_R1_H1_R1


/-!
# `Erdos1094.R1.H1.R1.H2`: the fixed-`k` bound for Selfridge exceptions

A pair `(n, k)` is an *exception* when `0 < k`, `2k ≤ n` and
`minFac C(n,k) > max (n/k) k`.  We show every exception has `n ≤ k! + k`.

Let `d = n / k` and `m = k * d`.  Then `m` is one of `n-k+1, …, n`, hence `m` divides
`n.descFactorial k = k! * C(n,k)`.  If a prime `p` divided both `m` and `C(n,k)`, then
`p ≥ minFac C(n,k) > max (n/k) k`; but `p ∣ m = k*d` forces `p ∣ k` or `p ∣ d`, both
impossible.  So `gcd m (C n k) = 1` and `m ∣ k!`.  Since `m > n - k`, we get
`n < m + k ≤ k! + k`.
-/



theorem OMA.solution : OMA.R_Erdos1094_erdos_1094_R1_H1_R1.H2 := by
  intro n k hk h2k hm
  have hk1 : 1 ≤ k := hk
  set d : ℕ := n / k with hd
  set m : ℕ := k * d with hmd
  have hd2 : 2 ≤ d := by
    rw [hd]
    exact (Nat.le_div_iff_mul_le hk).mpr (by simpa [Nat.mul_comm] using h2k)
  have hm_pos : 0 < m := by
    rw [hmd]; exact Nat.mul_pos hk (by omega)
  have hmod : n % k < k := Nat.mod_lt n hk
  have hn : n = n % k + m := by
    have h := Nat.mod_add_div n k
    rw [hmd, hd]
    omega
  have hm_gt : n - k < m := by omega
  have hm_le : m ≤ n := by omega
  -- `m` is one of the last `k` factors of `n.descFactorial k`
  have key : ∀ j : ℕ, ∀ a : ℕ, n - j < a → a ≤ n → a ∣ n.descFactorial j := by
    intro j
    induction j with
    | zero =>
      intro a h1 h2
      rw [Nat.descFactorial_zero]
      omega
    | succ j ih =>
      intro a h1 h2
      rw [Nat.descFactorial_succ]
      by_cases ha : a = n - j
      · rw [ha]
        exact dvd_mul_right (n - j) _
      · have hj : n - j < a := by omega
        exact dvd_mul_of_dvd_right (ih a hj h2) _
  have hm_dvd : m ∣ Nat.factorial k * n.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact key k m hm_gt hm_le
  -- `m` is coprime to the binomial coefficient
  have hcop : Nat.Coprime m (n.choose k) := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpC
    have hminle : (n.choose k).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpC
    have hpgt : max (n / k) k < p := lt_of_lt_of_le hm hminle
    have hpm' : p ∣ k * d := hmd ▸ hpm
    have hpd : p ∣ d := by
      rcases hp.dvd_mul.mp hpm' with h | h
      · exact absurd (Nat.le_of_dvd hk h) (by omega)
      · exact h
    have : p ≤ d := Nat.le_of_dvd (by omega) hpd
    omega
  have hm_fact : m ∣ Nat.factorial k := hcop.dvd_of_dvd_mul_right hm_dvd
  have hle : m ≤ Nat.factorial k := Nat.le_of_dvd (Nat.factorial_pos k) hm_fact
  omega


