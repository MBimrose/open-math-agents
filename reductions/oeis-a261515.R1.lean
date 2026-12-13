import OMAStatements.S_oeis_a261515
import Mathlib

/-!
# A261515, reduction R1: Sun's A261513 ratio conjecture gives the infinitude

A261515 lists the primes of the form `p(q) + p(r)` with `q` and `r` both prime
(`p` the partition function A000041).  Zhi-Wei Sun records in A261515 that his
conjecture in A261513 — every positive rational `r ≠ 1` is a ratio `m/n` of
positive integers with `p(prime m) + p(prime n)` prime — implies that A261515
has infinitely many terms.  This file formalises exactly that transfer.

* `H1` is the A261513 conjecture, restated verbatim (`partitionCount` in the
  statement files is, by definition, `Fintype.card (Nat.Partition ·)`).
* `H2` is the only finiteness input used: the level sets of the map
  `(m, n) ↦ p(prime m) + p(prime n)` are finite.  This is elementary — the
  partition function grows at least like the identity, so `p(prime m) ≤ v`
  forces `m ≤ v` — and strictly weaker than the conclusion.
* `main` proves `H1 → H2 → S.Infinite`.  If `S` were finite then, by `H2`, only
  finitely many good pairs `(m, n)` exist, hence only finitely many ratios
  `m/n`; but `H1` produces a good pair for *every* positive rational `≠ 1`.

Credit: @MBimrose
-/

namespace OMA.R_oeis_a261515_R1

open OMA.S_oeis_a261515

/-- H1: Sun's conjecture in A261513. -/
def H1 : Prop :=
  ∀ r : ℚ, 0 < r → r ≠ 1 → ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ r = (m : ℚ) / n ∧
    (partitionCount (Nat.nth Nat.Prime (m - 1)) +
      partitionCount (Nat.nth Nat.Prime (n - 1))).Prime

/-- H2: the level sets of `(m, n) ↦ p(prime m) + p(prime n)` are finite. -/
def H2 : Prop :=
  ∀ v : ℕ, {p : ℕ × ℕ | partitionCount (Nat.nth Nat.Prime (p.1 - 1)) +
    partitionCount (Nat.nth Nat.Prime (p.2 - 1)) = v}.Finite

private lemma prime_nth (m : ℕ) : (Nat.nth Nat.Prime (m - 1)).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (m - 1)

private lemma ratios_infinite : {r : ℚ | 0 < r ∧ r ≠ 1}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℚ) + 2) ?_ ?_
  · intro a b hab
    exact Nat.cast_injective (add_right_cancel hab)
  · intro n
    refine ⟨by positivity, ?_⟩
    intro h
    have h0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261515.main := by
  intro h1 h2 hS
  let val : ℕ × ℕ → ℕ := fun p =>
    partitionCount (Nat.nth Nat.Prime (p.1 - 1)) + partitionCount (Nat.nth Nat.Prime (p.2 - 1))
  let K : Set (ℕ × ℕ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ (val p).Prime}
  have hvalS : ∀ p ∈ K, val p ∈ S := by
    rintro ⟨m, n⟩ ⟨hm, hn, hp⟩
    exact ⟨hp, Nat.nth Nat.Prime (m - 1), Nat.nth Nat.Prime (n - 1),
      prime_nth m, prime_nth n, rfl⟩
  have hKfin : K.Finite := by
    have hcover : K ⊆ ⋃ v ∈ S, {p : ℕ × ℕ | val p = v} := by
      intro p hp
      exact Set.mem_iUnion.mpr ⟨val p, Set.mem_iUnion.mpr ⟨hvalS p hp, rfl⟩⟩
    exact (Set.Finite.biUnion hS fun v _ => h2 v).subset hcover
  have hRfin : ((fun p : ℕ × ℕ => (p.1 : ℚ) / p.2) '' K).Finite :=
    Set.Finite.image (fun p : ℕ × ℕ => (p.1 : ℚ) / p.2) hKfin
  have hsub : {r : ℚ | 0 < r ∧ r ≠ 1} ⊆ (fun p : ℕ × ℕ => (p.1 : ℚ) / p.2) '' K := by
    rintro r ⟨hr0, hr1⟩
    obtain ⟨m, n, hm, hn, hr, hp⟩ := h1 r hr0 hr1
    exact ⟨(m, n), ⟨hm, hn, hp⟩, hr.symm⟩
  exact (Set.Infinite.mono hsub ratios_infinite) hRfin

end OMA.R_oeis_a261515_R1
