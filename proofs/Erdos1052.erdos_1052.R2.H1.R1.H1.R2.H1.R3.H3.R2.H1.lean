import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3_H3_R2
import Mathlib

lemma odd_sq_mod_four (p : ℕ) (h : Odd p) : p ^ 2 % 4 = 1 := by
  obtain ⟨k, rfl⟩ := h
  have h1 : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
  rw [h1]; omega

lemma pow_mod_four_of_mod_one (p e : ℕ) (h : p % 4 = 1) : p ^ e % 4 = 1 := by
  have h1 : p ≡ 1 [MOD 4] := h
  have h2 := h1.pow e
  rw [one_pow] at h2
  show p ^ e % 4 = 1 % 4
  exact h2

lemma pow_mod_four_of_even_exp (p e : ℕ) (he : Even e) (hp : Odd p) : p ^ e % 4 = 1 := by
  obtain ⟨m, rfl⟩ := he
  have hp2 : p ^ 2 ≡ 1 [MOD 4] := odd_sq_mod_four p hp
  have h3 := hp2.pow m
  rw [one_pow] at h3
  have he' : p ^ (m + m) = (p ^ 2) ^ m := by rw [pow_add, pow_two, ← mul_pow]
  show p ^ (m + m) % 4 = 1 % 4
  rw [he']
  exact h3

lemma pow_three_mod_four (e : ℕ) (he : Odd e) : 3 ^ e % 4 = 3 := by
  obtain ⟨m, hm⟩ := he
  have hm' : e = 2 * m + 1 := by omega
  rw [hm']
  have h9 : (3 : ℕ) ^ (2 * m) = 9 ^ m := by rw [pow_mul]; norm_num
  have h9m : (9 : ℕ) ^ m % 4 = 1 := by
    have hbase : (9 : ℕ) ≡ 1 [MOD 4] := by norm_num
    have := hbase.pow m
    rw [one_pow] at this
    show 9 ^ m % 4 = 1 % 4
    exact this
  rw [pow_succ, h9]
  omega

lemma pow_two_dvd_iff_le_factorization (k n : ℕ) (hn : n ≠ 0) :
    2 ^ k ∣ n ↔ k ≤ n.factorization 2 := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero k (by norm_num)) hn]
  have hf : (2 ^ k).factorization = Finsupp.single 2 k :=
    Nat.Prime.factorization_pow Nat.prime_two
  rw [hf, Finsupp.single_le_iff]

lemma two_dvd_one_add_pow (p e : ℕ) (hp : Odd p) : 2 ∣ 1 + p ^ e := by
  have h1 : Odd (p ^ e) := Odd.pow hp
  have h2 : Even (p ^ e + 1) := h1.add_one
  have h3 : Even (1 + p ^ e) := by rw [Nat.add_comm]; exact h2
  exact even_iff_two_dvd.mp h3

theorem factorization_two_eq_one : ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1 := by
  intro p e hp hp2 h
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have h4 : p ^ e % 4 = 1 := by
    rcases h with he | h1
    · exact pow_mod_four_of_even_exp p e he hodd
    · exact pow_mod_four_of_mod_one p e h1
  have hn : 1 + p ^ e ≠ 0 := by omega
  have hdvd : 2 ∣ 1 + p ^ e := two_dvd_one_add_pow p e hodd
  have hndvd : ¬ 4 ∣ 1 + p ^ e := by
    intro hc
    have h0 : (1 + p ^ e) % 4 = 0 := Nat.mod_eq_zero_of_dvd hc
    rw [Nat.add_mod, h4] at h0
    omega
  have h1 : 1 ≤ (1 + p ^ e).factorization 2 :=
    (pow_two_dvd_iff_le_factorization 1 (1 + p ^ e) hn).mp (by simpa using hdvd)
  have h2 : (1 + p ^ e).factorization 2 ≤ 1 := by
    by_contra hc
    have hc2 : 2 ≤ (1 + p ^ e).factorization 2 := by omega
    have h4dvd : 2 ^ 2 ∣ 1 + p ^ e :=
      (pow_two_dvd_iff_le_factorization 2 (1 + p ^ e) hn).mpr hc2
    exact hndvd (by simpa using h4dvd)
  omega

theorem two_le_factorization_two : ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2 := by
  intro p e hp hp2 hp4 he
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have h3 : p ^ e % 4 = 3 := by
    have h1 : p ≡ 3 [MOD 4] := hp4
    have h2 := h1.pow e
    have h3' : 3 ^ e % 4 = 3 := pow_three_mod_four e he
    have h4 : 3 ^ e ≡ 3 [MOD 4] := h3'
    show p ^ e % 4 = 3 % 4
    exact h2.trans h4
  have hn : 1 + p ^ e ≠ 0 := by omega
  have hdvd : 4 ∣ 1 + p ^ e := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h3]
  have h4dvd : 2 ^ 2 ∣ 1 + p ^ e := by simpa using hdvd
  exact (pow_two_dvd_iff_le_factorization 2 (1 + p ^ e) hn).mp h4dvd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3_H3_R2.H1 := factorization_two_eq_one
