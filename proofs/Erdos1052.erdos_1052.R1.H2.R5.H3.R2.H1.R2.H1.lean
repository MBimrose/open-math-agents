import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H1_R2
import Mathlib

/-!
# Repeated odd prime powers contribute at most `25/18` to the unitary Euler product

Step `H1` of reduction `Erdos1052.erdos_1052.R1.H2.R5.H3.R2`: for every finite set `P` of primes
`p ≥ 3` and every exponent function `e` with `2 ≤ e p`,
`18 * ∏ p ∈ P, (1 + p ^ e p) ≤ 25 * ∏ p ∈ P, p ^ e p`, i.e. the reciprocal product
`∏ (1 + p ^ (-e p))` is at most `25/18`.

Proof. Divide by `∏ p ^ e p > 0` and bound each factor `1 + p ^ (-e p) ≤ 1 + p ^ (-2)`:
* at `p = 3` the factor is at most `1 + 1/9 = 10/9`;
* for `p ≥ 5` it is at most `p² / (p² - 1)`, and the product of `n² / (n² - 1)` over
  `n = 5, …, N` telescopes to `5N / (4(N+1)) < 5/4`;
so the whole product is at most `(10/9) * (5/4) = 25/18`.

This is the "Euler ceiling" input of the reduction: it bounds the contribution of the repeated odd
prime powers to the unitary abundancy factor.
-/

open Finset


lemma aux_g_pos {n : ℕ} (h : 5 ≤ n) : (0:ℚ) < (n:ℚ)^2 / ((n:ℚ)^2 - 1) := by
  have hn : (5:ℚ) ≤ (n:ℚ) := by exact_mod_cast h
  have hd : (0:ℚ) < (n:ℚ)^2 - 1 := by nlinarith
  positivity

lemma aux_g_one_le {n : ℕ} (h : 5 ≤ n) : (1:ℚ) ≤ (n:ℚ)^2 / ((n:ℚ)^2 - 1) := by
  have hn : (5:ℚ) ≤ (n:ℚ) := by exact_mod_cast h
  have hd : (0:ℚ) < (n:ℚ)^2 - 1 := by nlinarith
  rw [le_div_iff₀ hd]
  nlinarith

lemma aux_tel (N : ℕ) (hN : 5 ≤ N) :
    ∏ n ∈ Finset.Icc 5 N, ((n:ℚ)^2 / ((n:ℚ)^2 - 1)) = 5 * (N:ℚ) / (4 * ((N:ℚ) + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    have hd1 : (0:ℚ) < (N:ℚ)^2 - 1 := by
      have : (5:ℚ) ≤ (N:ℚ) := by exact_mod_cast hN
      nlinarith
    have hd2 : (0:ℚ) < ((N:ℚ)+1)^2 - 1 := by
      have : (5:ℚ) ≤ (N:ℚ) := by exact_mod_cast hN
      nlinarith
    rw [Finset.prod_Icc_succ_top (by omega : 5 ≤ N + 1), ih]
    push_cast
    field_simp
    ring

lemma aux_tel_le (N : ℕ) (hN : 5 ≤ N) :
    ∏ n ∈ Finset.Icc 5 N, ((n:ℚ)^2 / ((n:ℚ)^2 - 1)) ≤ 5/4 := by
  rw [aux_tel N hN]
  have hN5 : (5:ℚ) ≤ (N:ℚ) := by exact_mod_cast hN
  rw [div_le_iff₀ (by positivity : (0:ℚ) < 4 * ((N:ℚ) + 1))]
  nlinarith

lemma aux_subset_prod_le {N : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.Icc 5 N) :
    ∏ p ∈ T, ((p:ℚ)^2 / ((p:ℚ)^2 - 1)) ≤
      ∏ n ∈ Finset.Icc 5 N, ((n:ℚ)^2 / ((n:ℚ)^2 - 1)) := by
  have hone : (1:ℚ) ≤ ∏ x ∈ Finset.Icc 5 N \ T, ((x:ℚ)^2 / ((x:ℚ)^2 - 1)) := by
    apply Finset.one_le_prod
    intro x hx
    exact aux_g_one_le (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).1
  have hsplit := Finset.prod_sdiff (s₁ := T) (s₂ := Finset.Icc 5 N)
    (f := fun x => ((x:ℚ)^2 / ((x:ℚ)^2 - 1))) hT
  nlinarith [hsplit, hone, Finset.prod_pos (fun x hx => aux_g_pos (Finset.mem_Icc.mp (hT hx)).1)]

lemma aux_factor_three {e : ℕ} (he : 2 ≤ e) : (1 + 1/(3:ℚ)^e) ≤ 10/9 := by
  have h3 : (0:ℚ) < (3:ℚ)^e := by positivity
  have h9 : (9:ℚ) ≤ (3:ℚ)^e := by
    have h : (3:ℚ)^2 ≤ (3:ℚ)^e := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) he
    calc (9:ℚ) = (3:ℚ)^2 := by norm_num
      _ ≤ (3:ℚ)^e := h
  have expand : 10/9 - (1 + 1/(3:ℚ)^e) = ((3:ℚ)^e - 9)/(9 * (3:ℚ)^e) := by
    field_simp
    ring
  have hnn : (0:ℚ) ≤ ((3:ℚ)^e - 9)/(9 * (3:ℚ)^e) := div_nonneg (by linarith) (by positivity)
  linarith [expand, hnn]

lemma aux_factor_ge_five {p e : ℕ} (hp : Nat.Prime p) (h5 : 5 ≤ p) (he : 2 ≤ e) :
    (1 + 1/(p:ℚ)^e) ≤ (p:ℚ)^2 / ((p:ℚ)^2 - 1) := by
  have hp3 : (0:ℚ) < (p:ℚ) := by exact_mod_cast hp.pos
  have hpe : (0:ℚ) < (p:ℚ)^e := by positivity
  have hp2 : (5:ℚ) ≤ (p:ℚ) := by exact_mod_cast h5
  have hden : (0:ℚ) < (p:ℚ)^2 - 1 := by nlinarith
  have hpowsq : (p:ℚ)^2 ≤ (p:ℚ)^e := by exact_mod_cast Nat.pow_le_pow_right hp.pos he
  have hinv : 1/(p:ℚ)^e ≤ 1/(p:ℚ)^2 := by
    rw [one_div, one_div]
    exact inv_anti₀ (by positivity) hpowsq
  rw [le_div_iff₀ hden]
  have hstep : (1 + 1/(p:ℚ)^e) * ((p:ℚ)^2 - 1) ≤ (1 + 1/(p:ℚ)^2) * ((p:ℚ)^2 - 1) := by
    have h0 : (0:ℚ) ≤ (p:ℚ)^2 - 1 := hden.le
    nlinarith [hinv]
  have hcollapse : (1 + 1/(p:ℚ)^2) * ((p:ℚ)^2 - 1) = (p:ℚ)^2 - 1/(p:ℚ)^2 := by
    field_simp
    ring
  have hlt : (p:ℚ)^2 - 1/(p:ℚ)^2 ≤ (p:ℚ)^2 := by
    have : (0:ℚ) < 1/(p:ℚ)^2 := by positivity
    linarith
  linarith [hstep, hcollapse, hlt]

lemma aux_prod_ge_five_le (e : ℕ → ℕ) {T : Finset ℕ}
    (hT : ∀ p ∈ T, Nat.Prime p ∧ 5 ≤ p) (hTe : ∀ p ∈ T, 2 ≤ e p) :
    ∏ p ∈ T, (1 + 1/(p:ℚ)^(e p)) ≤ 5/4 := by
  have hfac : ∀ p ∈ T, (1 + 1/(p:ℚ)^(e p)) ≤ (p:ℚ)^2 / ((p:ℚ)^2 - 1) :=
    fun p hp => aux_factor_ge_five (hT p hp).1 (hT p hp).2 (hTe p hp)
  have h1 : ∏ p ∈ T, (1 + 1/(p:ℚ)^(e p)) ≤ ∏ p ∈ T, ((p:ℚ)^2 / ((p:ℚ)^2 - 1)) := by
    apply Finset.prod_le_prod (f := fun (p : ℕ) => 1 + 1/(p:ℚ)^(e p))
      (g := fun (p : ℕ) => (p:ℚ)^2 / ((p:ℚ)^2 - 1))
    · intro p hp
      have hppos : (0:ℚ) < (p : ℕ) := by exact_mod_cast (hT p hp).1.pos
      have hpe : (0:ℚ) < ((p : ℕ) : ℚ)^(e p) := by positivity
      have hone : (0:ℚ) < 1/((p : ℕ) : ℚ)^(e p) := by positivity
      linarith
    · intro p hp; exact hfac p hp
  set N : ℕ := max 5 (T.sum id) with hN
  have hTsub : T ⊆ Finset.Icc 5 N := by
    intro p hp
    rw [Finset.mem_Icc]
    refine ⟨(hT p hp).2, ?_⟩
    have hle : p ≤ T.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hp
    omega
  have h2 : ∏ p ∈ T, ((p:ℚ)^2 / ((p:ℚ)^2 - 1)) ≤
      ∏ n ∈ Finset.Icc 5 N, ((n:ℚ)^2 / ((n:ℚ)^2 - 1)) := aux_subset_prod_le hTsub
  have h4 : ∏ n ∈ Finset.Icc 5 N, ((n:ℚ)^2 / ((n:ℚ)^2 - 1)) ≤ 5/4 := aux_tel_le N (le_max_left _ _)
  linarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H1_R2.H1 := by
  intro P e hP
  have hPp : ∀ p ∈ P, Nat.Prime p := fun p hp => (hP p hp).1
  have hP3 : ∀ p ∈ P, 3 ≤ p := fun p hp => (hP p hp).2.1
  have hP2 : ∀ p ∈ P, 2 ≤ e p := fun p hp => (hP p hp).2.2
  have hfac : ∀ p ∈ P, ((1 + p ^ e p : ℕ) : ℚ) = (p:ℚ)^(e p) * (1 + 1/(p:ℚ)^(e p)) := by
    intro p hp
    have hpp : (0:ℚ) < (p:ℚ) := by exact_mod_cast (hPp p hp).pos
    push_cast
    field_simp
    ring
  have hC : ∏ p ∈ P, (1 + 1/(p:ℚ)^(e p)) ≤ 25/18 := by
    by_cases h3 : 3 ∈ P
    · have hT : ∀ p ∈ P.erase 3, Nat.Prime p ∧ 5 ≤ p := by
        intro p hp
        rw [Finset.mem_erase] at hp
        obtain ⟨hne, hpP⟩ := hp
        refine ⟨hPp p hpP, ?_⟩
        have h3p := hP3 p hpP
        rcases Nat.lt_or_ge p 5 with h | h
        · interval_cases p
          · exact absurd rfl hne
          · exact absurd (hPp 4 hpP) (by norm_num : ¬ Nat.Prime 4)
        · exact h
      have hTe : ∀ p ∈ P.erase 3, 2 ≤ e p := fun p hp => hP2 p (Finset.mem_erase.mp hp).2
      have hTbound := aux_prod_ge_five_le e hT hTe
      have hf3 : (1 + 1/(3:ℚ)^(e 3)) ≤ 10/9 := aux_factor_three (hP2 3 h3)
      rw [← Finset.prod_erase_mul P (fun p => 1 + 1/(p:ℚ)^(e p)) h3]
      have hpos1 : (0:ℚ) < ∏ p ∈ P.erase 3, (1 + 1/(p:ℚ)^(e p)) := by
        apply Finset.prod_pos
        intro p hp
        have hp' : (0:ℚ) < (p:ℚ)^(e p) := by
          have hppp : (0:ℚ) < (p : ℕ) := by exact_mod_cast (hPp p (Finset.mem_erase.mp hp).2).pos
          positivity
        positivity
      nlinarith [hTbound, hf3, hpos1]
    · have hT : ∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p := by
        intro p hp
        refine ⟨hPp p hp, ?_⟩
        have h3p := hP3 p hp
        rcases Nat.lt_or_ge p 5 with h | h
        · interval_cases p
          · exact absurd hp h3
          · exact absurd (hPp 4 hp) (by norm_num : ¬ Nat.Prime 4)
        · exact h
      exact le_trans (aux_prod_ge_five_le e hT hP2) (by norm_num)
  have hQ : (18:ℚ) * ∏ p ∈ P, ((1 + p ^ e p : ℕ) : ℚ) ≤
      (25:ℚ) * ∏ p ∈ P, ((p:ℚ) ^ (e p)) := by
    have hDpos : 0 < ∏ p ∈ P, (p:ℚ)^(e p) := by
      apply Finset.prod_pos
      intro p hp
      have hpp : (0:ℚ) < (p : ℕ) := by exact_mod_cast (hPp p hp).pos
      positivity
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
    nlinarith [hC, hDpos]
  exact_mod_cast hQ
