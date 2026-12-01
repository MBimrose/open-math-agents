import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H2_R2
import Mathlib

/-!
# Fewer than `k` prime factors above the `k`-th root

Step `H1` of reduction `Erdos1052.erdos_1052.R4.H1.R1.H2.R1.H2.R2`: a positive integer `m` has
strictly fewer than `k` distinct prime factors `p` with `p ^ k > m`.

Suppose instead that `k` of them exist. Passing to a `k`-element subset `T` of them, the product
`∏ p ∈ T, p` divides `m`: `T` consists of prime factors of `m`, the product over all prime factors
of `m` divides `m`, and a subproduct of a divisor still divides. So `(∏ p ∈ T, p) ^ k ≤ m ^ k`.
But each `p ∈ T` satisfies `p ^ k > m`, so `(∏ p ∈ T, p) ^ k = ∏ p ∈ T, p ^ k` is strictly larger
than `∏ p ∈ T, m = m ^ k`. The two bounds contradict. In particular `m ≥ 2` automatically, since
otherwise it would have no prime factors at all.

This is the "only the factors below a fixed power threshold need a uniform estimate" input of the
reduction: the prime factors of `1 + q` exceeding a power of `q` are counted away here.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H2_R2.H1 := by
  intro m k hm hk
  by_contra hcon
  have hcard : k ≤ (m.primeFactors.filter (fun p => m < p ^ k)).card := Nat.not_lt.mp hcon
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have hdvd : (∏ p ∈ T, p) ∣ m :=
    (Finset.prod_dvd_prod_of_subset T m.primeFactors (fun p => p)
      (hTsub.trans (Finset.filter_subset _ _))).trans (Nat.prod_primeFactors_dvd m)
  have hle : (∏ p ∈ T, p) ≤ m := Nat.le_of_dvd hm hdvd
  have hne : T.Nonempty := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨p₀, hp₀⟩ := hne
  have hbig : m ^ T.card < (∏ p ∈ T, p) ^ k := by
    rw [← Finset.prod_pow, ← Finset.prod_const (s := T) (b := m)]
    exact Finset.prod_lt_prod (f := fun _ => m) (g := fun p => p ^ k)
      (fun p _ => hm) (fun p hp => ((Finset.mem_filter.mp (hTsub hp)).2).le)
      ⟨p₀, hp₀, (Finset.mem_filter.mp (hTsub hp₀)).2⟩
  have hsmall : (∏ p ∈ T, p) ^ k ≤ m ^ k := Nat.pow_le_pow_left hle k
  rw [hTcard] at hbig
  exact absurd hbig (not_lt.mpr hsmall)
