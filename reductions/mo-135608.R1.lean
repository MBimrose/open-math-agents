-- Credit: @MBimrose
import OMAStatements.S_mo_135608

-- Reduction mo-135608.R1 of Euler's conjecture on `8 * n + 3`: the finite range `n ≤ 5000` is
-- PROVED here by a kernel-checked witness search (trial division with the `sqrt` bound), and the
-- open tail `5000 < n` is left as the remaining hypothesis.

/-!
# Euler's conjecture on `8 * n + 3`, split at `n = 5000`

The target is: for every `n ≥ 1` there are `k p` with `0 < k`, `p` prime and
`8 * n + 3 = (2 * k - 1) ^ 2 + 2 * p`.

* `trial_sound` / `trial_complete`: trial division with the `sqrt` bound decides primality
  (Mathlib's `Nat.prime_def_le_sqrt`), cheaply enough for a kernel evaluation;
* `search_sound`: a hit of the search `k ∈ [1, B]` gives a witness pair `(k, p)`;
* `range_sound`: running that search for every `n ∈ [1, N]` gives the statement on the whole range;
* `finite`: evaluates the range check for `n ≤ 5000` in the kernel — the largest witness needed is
  `k = 68`, at `n = 4451` — so `H1` is PROVED outright;
* `H2` is the open tail `5000 < n`.
-/

namespace OMA.R_mo_135608_R1

/-- Trial division with the `sqrt` bound: soundness. -/
lemma trial_sound (q : ℕ)
    (h : (decide (2 ≤ q) && ((List.range (Nat.sqrt q + 1)).all fun d =>
      decide (d < 2) || decide (q < d * d) || decide (q % d ≠ 0))) = true) :
    Nat.Prime q := by
  rw [Bool.and_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by simpa using h2, ?_⟩
  intro m hm2 hms hmvd
  rw [List.all_eq_true] at hall
  have hmem : m ∈ List.range (Nat.sqrt q + 1) := List.mem_range.mpr (by omega)
  have hm := hall m hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hm
  rcases hm with (h | h) | h
  · omega
  · have h1 : m * m ≤ Nat.sqrt q * Nat.sqrt q := Nat.mul_le_mul hms hms
    have h2' := Nat.sqrt_le q
    omega
  · exact h (Nat.mod_eq_zero_of_dvd hmvd)

/-- Trial division with the `sqrt` bound: completeness. -/
lemma trial_complete {q : ℕ} (hq : Nat.Prime q) :
    (decide (2 ≤ q) && ((List.range (Nat.sqrt q + 1)).all fun d =>
      decide (d < 2) || decide (q < d * d) || decide (q % d ≠ 0))) = true := by
  rw [Bool.and_eq_true]
  refine ⟨by simpa using hq.two_le, ?_⟩
  rw [List.all_eq_true]
  intro d _
  by_cases h2 : d < 2
  · simp [h2]
  by_cases hdd : d * d ≤ q
  · have hne : q % d ≠ 0 := by
      intro hzero
      exact (Nat.prime_def_le_sqrt.mp hq).2 d (by omega) (Nat.le_sqrt.mpr hdd)
        (Nat.dvd_of_mod_eq_zero hzero)
    simp [h2, hne]
  · have hlt : q < d * d := by omega
    simp [h2, hlt]

/-- A hit of the bounded witness search `k ∈ [1, B]` gives a pair `(k, p)` for the target. -/
lemma search_sound (n B : ℕ)
    (h : ((List.range (B + 1)).any fun k =>
      decide (0 < k) &&
      decide (0 < (8 * n + 3 - (2 * k - 1) ^ 2) / 2) &&
      decide (2 * ((8 * n + 3 - (2 * k - 1) ^ 2) / 2) + (2 * k - 1) ^ 2 = 8 * n + 3) &&
      (decide (2 ≤ (8 * n + 3 - (2 * k - 1) ^ 2) / 2) &&
        ((List.range (Nat.sqrt ((8 * n + 3 - (2 * k - 1) ^ 2) / 2) + 1)).all fun d =>
          decide (d < 2) ||
          decide ((8 * n + 3 - (2 * k - 1) ^ 2) / 2 < d * d) ||
          decide ((8 * n + 3 - (2 * k - 1) ^ 2) / 2 % d ≠ 0)))) = true) :
    ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8 * n + 3 = (2 * k - 1) ^ 2 + 2 * p := by
  rw [List.any_eq_true] at h
  obtain ⟨k, -, hk⟩ := h
  rw [Bool.and_eq_true] at hk
  obtain ⟨hk1, h4⟩ := hk
  rw [Bool.and_eq_true] at hk1
  obtain ⟨hk2, h3⟩ := hk1
  rw [Bool.and_eq_true] at hk2
  obtain ⟨h1, h2⟩ := hk2
  refine ⟨k, (8 * n + 3 - (2 * k - 1) ^ 2) / 2, by simpa using h1, trial_sound _ h4, ?_⟩
  have h3' : 2 * ((8 * n + 3 - (2 * k - 1) ^ 2) / 2) + (2 * k - 1) ^ 2 = 8 * n + 3 := by
    simpa using h3
  omega

/-- The witness search, run for every `n ∈ [1, N]`, gives the statement on that range. -/
lemma range_sound (N B : ℕ)
    (h : ((List.range (N + 1)).all fun n =>
      !(decide (0 < n)) ||
      ((List.range (B + 1)).any fun k =>
        decide (0 < k) &&
        decide (0 < (8 * n + 3 - (2 * k - 1) ^ 2) / 2) &&
        decide (2 * ((8 * n + 3 - (2 * k - 1) ^ 2) / 2) + (2 * k - 1) ^ 2 = 8 * n + 3) &&
        (decide (2 ≤ (8 * n + 3 - (2 * k - 1) ^ 2) / 2) &&
          ((List.range (Nat.sqrt ((8 * n + 3 - (2 * k - 1) ^ 2) / 2) + 1)).all fun d =>
            decide (d < 2) ||
            decide ((8 * n + 3 - (2 * k - 1) ^ 2) / 2 < d * d) ||
            decide ((8 * n + 3 - (2 * k - 1) ^ 2) / 2 % d ≠ 0))))) = true) :
    ∀ n : ℕ, 0 < n → n ≤ N →
      ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8 * n + 3 = (2 * k - 1) ^ 2 + 2 * p := by
  intro n hn0 hnN
  rw [List.all_eq_true] at h
  have hmem : n ∈ List.range (N + 1) := List.mem_range.mpr (by omega)
  have hn := h n hmem
  rw [Bool.or_eq_true] at hn
  rcases hn with hskip | hchk
  · exact absurd hn0 (by simpa using hskip)
  · exact search_sound n B hchk

/-- Finite range: every `n` with `0 < n ≤ 5000` has a witness pair. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 5000 →
    ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8 * n + 3 = (2 * k - 1) ^ 2 + 2 * p

/-- Open tail: the same statement for every `n > 5000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n →
    ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8 * n + 3 = (2 * k - 1) ^ 2 + 2 * p

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- The finite range, proved outright: every `n ≤ 5000` passes the kernel-checked search. -/
theorem finite : H1 := by
  intro n hn0 hnN
  exact range_sound 5000 68 (by decide +kernel) n hn0 hnN

/-- The two ranges cover every positive `n`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_135608.main := by
  intro h1 h2 n hn0
  rcases Nat.lt_or_ge 5000 n with h | h
  · exact h2 n h
  · exact h1 n hn0 h

end OMA.R_mo_135608_R1
