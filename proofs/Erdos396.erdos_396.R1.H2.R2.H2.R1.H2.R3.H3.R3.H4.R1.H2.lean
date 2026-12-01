import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R3_H4_R1
import Mathlib.Tactic

/-!
# H2 of reduction `R1.H2.R2.H2.R1.H2.R3.H3.R3.H4.R1`: residue windows of a prime power dividing `n + 1`

Let `p` be prime, `0 < n` and `p ^ L ∣ n + 1`.  We count the indices
`j ∈ [1, Nat.log p (2 * n)]` whose residue window is wide, `p ^ j ≤ 2 * (n % p ^ j)`.
Every `j` with `1 ≤ j ≤ L` qualifies, for two reasons.

* `p ^ j ∣ n + 1`, so `n ≡ -1 (mod p ^ j)`, i.e. `n % p ^ j + 1 = p ^ j`; then
  `p ^ j ≤ 2 * (n % p ^ j)` because `p ^ j ≥ 2` (`p` is prime, `j ≥ 1`).
* `p ^ j ≤ p ^ L ≤ n + 1 ≤ 2 * n`, so `j ≤ Nat.log p (2 * n)`.

Hence the filtered index set has at least `L` elements.  This is the lift-count step used to feed
the Legendre exponent of `Nat.factorial L + Nat.choose n L` into `H1` of the same reduction (see
`theorem main` in the merged file: `(h1 …).trans (h2 n p (k + 1) …)`).
-/

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R3_H4_R1.H2 := by
  intro n p L hp hn hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : 1 < p := hp.one_lt
  -- Every `j ∈ [1, L]` belongs to the filtered index set.
  have hstep : ∀ j ∈ Finset.Icc 1 L,
      j ∈ (Finset.Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨hj1, hjL⟩ := hj
    have hppos : 0 < p := by omega
    have hpjpos : 0 < p ^ j := pow_pos hppos j
    have hpj2 : 2 ≤ p ^ j := by
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := pow_le_pow_right' (by omega : 1 ≤ p) hj1
    -- `p ^ j` divides `n + 1`
    have hdvdj : p ^ j ∣ n + 1 := dvd_trans (Nat.pow_dvd_pow p hjL) hdvd
    -- the log cutoff is high enough
    have hlog : j ≤ Nat.log p (2 * n) := by
      refine Nat.le_log_of_pow_le hp1 ?_
      have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hdvdj
      omega
    -- the residue window is wide: `n % p ^ j + 1 = p ^ j`
    have hres : n % p ^ j + 1 = p ^ j := by
      have h0 : (n + 1) % p ^ j = 0 := Nat.mod_eq_zero_of_dvd hdvdj
      have hone : (1 : ℕ) % p ^ j = 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : (n % p ^ j + 1) % p ^ j = 0 := by
        rw [← hone, ← Nat.add_mod]
        exact h0
      have hdvd' : p ^ j ∣ n % p ^ j + 1 := Nat.dvd_of_mod_eq_zero h1
      have hpos : 0 < n % p ^ j + 1 := Nat.zero_lt_succ _
      have hle := Nat.le_of_dvd hpos hdvd'
      have hlt := Nat.mod_lt n hpjpos
      exact le_antisymm (by simpa [Nat.succ_eq_add_one] using Nat.succ_le_of_lt hlt) hle
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hj1, hlog⟩, by omega⟩
  have hcard := Finset.card_le_card hstep
  simp only [Nat.card_Icc] at hcard
  omega
