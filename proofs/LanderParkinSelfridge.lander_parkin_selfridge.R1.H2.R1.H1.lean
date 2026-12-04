import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1

-- Step LanderParkinSelfridge.lander_parkin_selfridge.R1.H2.R1.H1: hypothesis H1 of reduction
-- LanderParkinSelfridge.lander_parkin_selfridge.R1.H2.R1
-- Credit: @MBimrose

/-!
# Primitive non-existence implies the general Lander–Parkin–Selfridge bound

The merged reduction `R1.H2.R1` reduces the `k ≥ 5` half of the Lander–Parkin–Selfridge
conjecture to a *primitive* form: no prime divides every entry on both sides, `n ≤ m`, and
`n + m < k`.  This file proves the bridging hypothesis `H1` of that reduction, i.e. that the
primitive non-existence statement implies the general one

  `∑ i, x i ^ k = ∑ j, y j ^ k  ⇒  k ≤ n + m`.

## Argument

Work in the contrapositive: assume `n + m < k` and a solution.  If some prime `p` divides every
entry on both sides, then `∑ i, x i ^ k = p ^ k * ∑ i, (x i / p) ^ k` and likewise on the right,
so cancelling `p ^ k` gives a solution of the same shape for the divided tuples.  The divided
tuples are still positive, still cross-distinct (divide the cross-inequality by `p`), and the
power sum strictly decreases (`p ^ k ≥ 2 ≤`, the new sum is positive).  Iterating — formalised as
strong induction on the power sum `∑ i, x i ^ k` — terminates at a tuple on which no prime divides
every entry of both sides, i.e. a primitive one, to which the hypothesis applies.  The side
ordering is handled by the left–right symmetry of every hypothesis and of the conclusion.
-/

open scoped BigOperators

namespace LpsPrimitiveStep

/-- Dividing every entry by a common prime divisor factors the `k`-th power sum. -/
theorem powSum_div {p k : ℕ} {n : ℕ} (x : Fin n → ℕ) (h : ∀ i, p ∣ x i) :
    ∑ i, x i ^ k = p ^ k * ∑ i, (x i / p) ^ k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have : p ^ k * (x i / p) ^ k = x i ^ k := by
    rw [← Nat.mul_pow, Nat.mul_div_cancel' (h i)]
  exact this.symm

/-- An integer divided by a positive divisor of it stays positive. -/
theorem div_pos_of_dvd {p : ℕ} (hp : 0 < p) {a : ℕ} (ha : 0 < a) (h : p ∣ a) :
    0 < a / p :=
  Nat.div_pos (Nat.le_of_dvd ha h) hp

/-- `1 < p ^ k` for a prime `p` and `1 ≤ k`. -/
theorem one_lt_pow_of_prime {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : 1 < p ^ k :=
  one_lt_pow' hp.one_lt (by omega)

/-- **Descent to a primitive tuple.**  Every positive cross-distinct solution of the degree-`k`
power-sum equation can be divided down by common prime factors until no prime divides every
entry on both sides; the equation, the positivity, and the cross-distinctness all survive. -/
theorem descent (k : ℕ) (hk : 1 ≤ k) :
    ∀ S : ℕ, ∀ (n m : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ),
      0 < n → (∀ i, 0 < x i) → (∀ j, 0 < y j) → (∀ i j, x i ≠ y j) →
      ∑ i, x i ^ k = S → ∑ i, x i ^ k = ∑ j, y j ^ k →
      ∃ (x' : Fin n → ℕ) (y' : Fin m → ℕ),
        (∀ i, 0 < x' i) ∧ (∀ j, 0 < y' j) ∧ (∀ i j, x' i ≠ y' j) ∧
        (∀ p : ℕ, p.Prime → (∃ i, ¬ p ∣ x' i) ∨ (∃ j, ¬ p ∣ y' j)) ∧
        ∑ i, x' i ^ k = ∑ j, y' j ^ k := by
  intro S
  induction S using Nat.strong_induction_on with
  | _ S ih =>
    intro n m x y hn hx hy hne hS heq
    by_cases hprim : ∀ p : ℕ, p.Prime → (∃ i, ¬ p ∣ x i) ∨ (∃ j, ¬ p ∣ y j)
    · exact ⟨x, y, hx, hy, hne, hprim, heq⟩
    · push Not at hprim
      obtain ⟨p, hp, hpx, hpy⟩ := hprim
      have hp0 : 0 < p := hp.pos
      have hfx : ∑ i, x i ^ k = p ^ k * ∑ i, (x i / p) ^ k := powSum_div x hpx
      have hfy : ∑ j, y j ^ k = p ^ k * ∑ j, (y j / p) ^ k := powSum_div y hpy
      have hAB : ∑ i, (x i / p) ^ k = ∑ j, (y j / p) ^ k := by
        rw [hfx, hfy] at heq
        exact Nat.mul_left_cancel (Nat.pow_pos hp0) heq
      have hx' : ∀ i, 0 < x i / p := fun i => div_pos_of_dvd hp0 (hx i) (hpx i)
      have hApos : 0 < ∑ i, (x i / p) ^ k :=
        Finset.sum_pos (fun i _ => Nat.pow_pos (hx' i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hne' : ∀ i j, x i / p ≠ y j / p := by
        intro i j hij
        refine hne i j ?_
        calc x i = p * (x i / p) := (Nat.mul_div_cancel' (hpx i)).symm
          _ = p * (y j / p) := by rw [hij]
          _ = y j := Nat.mul_div_cancel' (hpy j)
      have hlt : ∑ i, (x i / p) ^ k < S := by
        have h1lt : 1 < p ^ k := one_lt_pow_of_prime hp hk
        have hmul : (∑ i, (x i / p) ^ k) * 1 < (∑ i, (x i / p) ^ k) * p ^ k :=
          Nat.mul_lt_mul_of_pos_left h1lt hApos
        rw [Nat.mul_one, Nat.mul_comm _ (p ^ k)] at hmul
        rw [← hS, hfx]
        exact hmul
      exact ih _ hlt n m (fun i => x i / p) (fun j => y j / p) hn hx'
        (fun j => div_pos_of_dvd hp0 (hy j) (hpy j)) hne' rfl hAB

end LpsPrimitiveStep

open LpsPrimitiveStep in
/-- **Hypothesis `H1` of the merged reduction `R1.H2.R1`.** -/
theorem OMA.solution :
    OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1.H1 := by
  intro hprim k n m x y hk hn hm hx hy hne heq
  by_contra hcon
  push Not at hcon
  obtain ⟨x', y', hx', hy', hne', hprim', heq'⟩ :=
    descent k (by omega) (∑ i, x i ^ k) n m x y hn hx hy hne rfl heq
  rcases le_total n m with hnm | hmn
  · exact hprim k n m x' y' hk hn hnm hcon hx' hy' hne' hprim' heq'
  · refine hprim k m n y' x' hk hm hmn (by omega) hy' hx' (fun j i => Ne.symm (hne' i j)) ?_ heq'.symm
    intro p hp
    rcases hprim' p hp with h | h
    · exact Or.inr h
    · exact Or.inl h
