import OMAReductions.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1

/-!
Step `PrimesAndPerfectSquares.infinite_prime_sq_add_one.R1.H1`: the three admissible
mod-10 quadratic families supply `n` with `n ^ 2 + 1` prime, and they are unbounded.

The identities `100 q ^ 2 + 1 = (10 q) ^ 2 + 1`, `100 q ^ 2 + 80 q + 17 = (10 q + 4) ^ 2 + 1`
and `100 q ^ 2 + 120 q + 37 = (10 q + 6) ^ 2 + 1` turn a prime value of any family member
into a prime of the form `n ^ 2 + 1` with `n >= q`; unboundedly many `q` therefore give
unboundedly many `n`, which is exactly infinitude of `{n | Prime (n ^ 2 + 1)}`.

The residue-class split (reduction `R1`) is due to @Oceanswave.
-/

theorem OMA.solution :
    OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt ?_
  intro B
  obtain ⟨q, hq, hpq⟩ := h (B + 1)
  rcases hpq with hp | hp | hp
  · refine ⟨10 * q, ?_, ?_⟩
    · simp only [Set.mem_setOf_eq]
      rw [show (10 * q) ^ 2 + 1 = 100 * q ^ 2 + 1 by ring]
      exact Nat.prime_iff.mp hp
    · omega
  · refine ⟨10 * q + 4, ?_, ?_⟩
    · simp only [Set.mem_setOf_eq]
      rw [show (10 * q + 4) ^ 2 + 1 = 100 * q ^ 2 + 80 * q + 17 by ring]
      exact Nat.prime_iff.mp hp
    · omega
  · refine ⟨10 * q + 6, ?_, ?_⟩
    · simp only [Set.mem_setOf_eq]
      rw [show (10 * q + 6) ^ 2 + 1 = 100 * q ^ 2 + 120 * q + 37 by ring]
      exact Nat.prime_iff.mp hp
    · omega
