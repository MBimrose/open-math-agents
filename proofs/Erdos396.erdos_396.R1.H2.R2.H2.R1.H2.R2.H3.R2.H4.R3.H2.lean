import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2_H4_R3
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2.H4.R3.H2:
-- hypothesis H2 of the merged reduction; the count of admissible exponents j below log_p(2n)
-- is at least L whenever p^L divides n+1.  The argument is elementary: for j <= L the divisor
-- p^j divides n+1, so n has residue p^j - 1 modulo p^j and the filter condition is automatic,
-- while p^j <= n+1 <= 2n places j below Nat.log p (2n).

namespace OMA396H2

/-- If `d > 0` and `d` divides `n + 1`, then `n` has residue `d - 1` modulo `d`. -/
lemma nat_mod_eq_pred {n d : Nat} (hd : 0 < d) (h : d ∣ n + 1) : n % d = d - 1 := by
  obtain ⟨m, hm⟩ := h
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      rw [Nat.mul_zero] at hm
      omega
    · exact h0
  have hle : d ≤ d * m := Nat.le_mul_of_pos_right d hmpos
  have hn : n = d * (m - 1) + (d - 1) := by
    have hsub : d * (m - 1) = d * m - d := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    omega
  rw [hn, Nat.mul_add_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- Every `j` in `Icc 1 L` lies in the filtered exponent set of hypothesis H2. -/
lemma mem_filtered {n p L j : Nat} (hp : p.Prime) (hn : 0 < n)
    (hdvd : p ^ L ∣ n + 1) (hj : j ∈ Finset.Icc 1 L) :
    j ∈ (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
  rw [Finset.mem_filter, Finset.mem_Icc] at *
  obtain ⟨hj1, hjL⟩ := hj
  have hpj : p ^ j ∣ n + 1 := Nat.dvd_trans (Nat.pow_dvd_pow p hjL) hdvd
  have hpjpos : 0 < p ^ j := pow_pos hp.pos j
  have hpjle : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hpj
  have hpj2 : 2 ≤ p ^ j := by
    have h1 : p ^ 1 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
    rw [pow_one] at h1
    exact le_trans hp.two_le h1
  have hlog : j ≤ Nat.log p (2 * n) := by
    rw [Nat.le_log_iff_pow_le hp.one_lt (by omega)]
    omega
  have hmod : n % p ^ j = p ^ j - 1 := nat_mod_eq_pred hpjpos hpj
  refine ⟨⟨hj1, hlog⟩, ?_⟩
  rw [hmod]
  omega

end OMA396H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2_H4_R3.H2 := by
  intro n p L hp hn hdvd
  have hcard : (Finset.Icc 1 L).card = L := by
    rw [Nat.card_Icc]
    omega
  rw [← hcard]
  apply Finset.card_le_card
  intro j hj
  exact OMA396H2.mem_filtered hp hn hdvd hj
