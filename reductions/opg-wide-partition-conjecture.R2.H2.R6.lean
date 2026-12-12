-- Credit: @MBimrose
import OMAReductions.R_opg_wide_partition_conjecture_R2

-- Reduction opg-wide-partition-conjecture.R2.H2.R6 of step opg-wide-partition-conjecture.R2.H2

/-!
# Refinement of the step `opg-wide-partition-conjecture.R2.H2`: one infinite family proved

The step `R2.H2` says: a wide partition with a part `a` occurring exactly twice, every other part
occurring at most once, and some part below `a`, is Latin.  (The sibling reductions `R2.H2.R2`,
`R2.H2.R3`, `R2.H2.R5` of the same step remove other infinite families: respectively the doubled
maximum with no part `a-2`, the two-value shapes `(a, a, b)`, and the doubled maximum with a
missing part.)

This file proves outright an infinite family of shapes that has **many distinct part values**,
namely the endpoint family of the `a >= 7` residual of `R2.H2.R1.H1.R1` corresponding to the set
`lo = {1}` of "small" values: the doubled part `a` is non-minimal, `1` is below `a`, and every
value `v` with `2 <= v < a` is replaced by the forced part `a + v`.  The shape is

    S1 a = (2a-1, 2a-2, ..., a+2, a, a, 1)        (length `a+1`, largest part `2a-1`),

and it is Latin for **every** `a >= 3` (`latin_S1` below), via the explicit tableau

* rows of the long tail `2a-1, ..., a+2`: `T i j = lam_i - j` (backwards fill);
* the two equal rows of length `a`: the explicit permutations
  `pi1 = (2, a, a-1, ..., 3, 1)` and `pi2 = (a, a-1, ..., 3, 1, 2)`, which agree in no column;
* the last row: the constant `1` in column `0`.

The obstruction that defeats a uniform backwards fill (two equal rows cannot both be reversals
once the long tail is filled backwards) is thus dissolved by using two *different* permutations of
`1..a` for the equal rows.  Column injectivity is then elementary: at column `j` a tail row of
length `L >= a+2` holds `L - j >= a+2-j`, while both equal rows hold a value `<= a+1-j`; the
singleton row touches only column `0`, where the equal rows hold `2` and `a`.

The two residuals `H1` and `H2` are the strict weakenings of `R2.H2` obtained by removing exactly this family, and

    theorem main : H1 → H2 → R2.H2

assembles the step from the two residuals plus the proved family.  Every shape not of the form `S1 a`
with `a >= 3` stays in the residuals.  The family is non-vacuous inside `R2.H2`: `S1 a` has exactly
two parts equal to `a`, all other parts distinct, and a part below `a`; its wideness
(`card = a+1 <= 2a-1 = sup`) is the measured fact of this lane recorded in `H2-REPORT.md` (all
`2^(a-2)-1` admissible `lo` are wide for `a = 7..12`); `main` does not need it.

Remaining gap in the `lo`-family framework, exactly: for an arbitrary admissible `lo` (`1 in lo`, `lo` a strict subset of
`1..a-1`) the same framework (backwards fill on the long tail and on the `lo` rows) leaves the two
equal rows as the only free choice, the reversal `a - j` is always available for one of them, and
the second row must be a derangement `sigma` of `1..a` with `sigma v <= v+1` and `a + sigma v - v`
outside `lo` for every `v`.  That derangement need not exist for this framework (it fails for
`a = 7`, `lo = {1,3,5}`), but the family is Latin there: an exact search finds a signed cyclic
shift filling for all 31 (`a = 7`) and all 63 (`a = 8`) admissible `lo`.  So the remaining
obligation is a uniform shift-assignment rule for the equal rows, not existence.  The root wide
partition conjecture remains open in the literature; nothing here claims it.  The actual residuals `H1`
and `H2` retain every non-`S1` shape of `R2.H2`.

Every lemma used below is proved in this file; nothing is taken from another development.  The
file uses only `propext`, `Classical.choice`, `Quot.sound`.
-/


namespace OMA.R_opg_wide_partition_conjecture_R2_H2_R6

open OMA.S_opg_wide_partition_conjecture

/-! ### 1. The shape -/

/-- The parts of `S(a, {1}) = (2a-1, 2a-2, …, a+2, a, a, 1)`, already in weakly decreasing order. -/
private def S1 (a : ℕ) : List ℕ := (List.range (a - 2)).map (fun k => 2 * a - 1 - k) ++ [a, a, 1]

/-- Sorting an already weakly decreasing list gives the list back. -/
theorem sortedParts_coe_eq {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    sortedParts (↑l : Multiset ℕ) = l := by
  rw [sortedParts, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ h

/-- `S1 a` is weakly decreasing. -/
theorem S1_pairwise {a : ℕ} (ha : 3 ≤ a) : (S1 a).Pairwise (· ≥ ·) := by
  unfold S1
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp (fun h => ?_) List.pairwise_le_range
    omega
  · rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
    simp only [List.not_mem_nil, List.mem_cons, forall_eq_or_imp, List.Pairwise.nil, and_true,
      List.mem_singleton, IsEmpty.forall_iff, implies_true, List.not_mem_nil]
    omega
  · intro x hx y hy
    rw [List.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [List.mem_range] at hk
    simp only [List.mem_cons] at hy
    rcases hy with rfl | rfl | rfl | hnil
    · omega
    · omega
    · omega
    · simp at hnil

/-- `sortedParts` of `S1 a`. -/
theorem sortedParts_S1 {a : ℕ} (ha : 3 ≤ a) :
    sortedParts ((S1 a : List ℕ) : Multiset ℕ) = S1 a :=
  sortedParts_coe_eq (S1_pairwise ha)

theorem S1_length {a : ℕ} (ha : 3 ≤ a) : (S1 a).length = a + 1 := by
  unfold S1
  rw [List.length_append, List.length_map, List.length_range]
  simp
  omega

/-! ### 2. Row lengths -/

theorem rowLen_S1_big {a i : ℕ} (ha : 3 ≤ a) (hi : i + 3 ≤ a) :
    rowLen ((S1 a : List ℕ) : Multiset ℕ) i = 2 * a - 1 - i := by
  have hlen : ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length = a - 2 := by
    simp
  have hlt : i < ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length := by
    rw [hlen]; omega
  unfold rowLen
  rw [sortedParts_S1 ha]
  simp only [S1]
  rw [List.getD_append _ _ _ _ hlt, List.getD_eq_getElem _ _ hlt, List.getElem_map,
    List.getElem_range (by simpa using hlt)]

theorem rowLen_S1_p1 {a i : ℕ} (ha : 3 ≤ a) (hi : i + 2 = a) :
    rowLen ((S1 a : List ℕ) : Multiset ℕ) i = a := by
  have hlen : ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length = a - 2 := by
    simp
  have hle : ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length ≤ i := by
    rw [hlen]; omega
  have hidx : i - ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length = 0 := by
    rw [hlen]; omega
  unfold rowLen
  rw [sortedParts_S1 ha]
  simp only [S1]
  rw [List.getD_append_right _ _ _ _ hle, hidx]
  simp

theorem rowLen_S1_p2 {a i : ℕ} (ha : 3 ≤ a) (hi : i + 1 = a) :
    rowLen ((S1 a : List ℕ) : Multiset ℕ) i = a := by
  have hlen : ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length = a - 2 := by
    simp
  have hle : ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length ≤ i := by
    rw [hlen]; omega
  have hidx : i - ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length = 1 := by
    rw [hlen]; omega
  unfold rowLen
  rw [sortedParts_S1 ha]
  simp only [S1]
  rw [List.getD_append_right _ _ _ _ hle, hidx]
  simp

theorem rowLen_S1_one {a i : ℕ} (ha : 3 ≤ a) (hi : i = a) :
    rowLen ((S1 a : List ℕ) : Multiset ℕ) i = 1 := by
  have hlen : ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length = a - 2 := by
    simp
  have hle : ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length ≤ i := by
    rw [hlen]; omega
  have hidx : i - ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length = 2 := by
    rw [hlen]; omega
  unfold rowLen
  rw [sortedParts_S1 ha]
  simp only [S1]
  rw [List.getD_append_right _ _ _ _ hle, hidx]
  simp

theorem rowLen_S1_zero {a i : ℕ} (ha : 3 ≤ a) (hi : a < i) :
    rowLen ((S1 a : List ℕ) : Multiset ℕ) i = 0 := by
  have hlen : (S1 a).length = a + 1 := S1_length ha
  unfold rowLen
  rw [sortedParts_S1 ha, List.getD_eq_default _ _ (by rw [hlen]; omega)]

/-! ### 3. The two equal rows: explicit permutations `pi1`, `pi2` of `{1, …, a}` -/

/-- Row `a-2`: `(2, a, a-1, …, 3, 1)`. -/
private def pi1 (a j : ℕ) : ℕ := if j = a - 1 then 1 else if j = 0 then 2 else a + 1 - j

/-- Row `a-1`: `(a, a-1, …, 3, 1, 2)`. -/
private def pi2 (a j : ℕ) : ℕ := if j = a - 1 then 2 else if j = a - 2 then 1 else a - j

theorem pi1_spec {a j : ℕ} (ha : 3 ≤ a) (hj : j < a) :
    1 ≤ pi1 a j ∧ pi1 a j ≤ a ∧ pi1 a j + j ≤ a + 1 := by
  simp only [pi1]; split_ifs <;> omega

theorem pi2_spec {a j : ℕ} (ha : 3 ≤ a) (hj : j < a) :
    1 ≤ pi2 a j ∧ pi2 a j ≤ a ∧ pi2 a j + j ≤ a + 1 := by
  simp only [pi2]; split_ifs <;> omega

theorem pi1_inj {a j j' : ℕ} (ha : 3 ≤ a) (hj : j < a) (hj' : j' < a)
    (h : pi1 a j = pi1 a j') : j = j' := by
  simp only [pi1] at h
  split_ifs at h <;> omega

theorem pi2_inj {a j j' : ℕ} (ha : 3 ≤ a) (hj : j < a) (hj' : j' < a)
    (h : pi2 a j = pi2 a j') : j = j' := by
  simp only [pi2] at h
  split_ifs at h <;> omega

/-- The two equal rows disagree in every column. -/
theorem pi_ne {a j : ℕ} (ha : 3 ≤ a) (hj : j < a) : pi1 a j ≠ pi2 a j := by
  simp only [pi1, pi2]
  split_ifs <;> omega

theorem pi1_zero {a : ℕ} (ha : 3 ≤ a) : pi1 a 0 = 2 := by
  simp only [pi1]; split_ifs <;> omega

theorem pi2_zero {a : ℕ} (ha : 3 ≤ a) : pi2 a 0 = a := by
  simp only [pi2]; split_ifs <;> omega

/-! ### 4. The tableau -/

/-- Rows: `i ≤ a-3` are the long tail `2a-1, …, a+2` (filled backwards), `i = a-2, a-1` are
the two equal rows of length `a`, and `i = a` is the singleton `1`. -/
private def T (a i j : ℕ) : ℕ :=
  if i + 3 ≤ a then (2 * a - 1 - i) - j
  else if i + 2 = a then pi1 a j
  else if i + 1 = a then pi2 a j
  else if i = a then if j = 0 then 1 else 0
  else 0

theorem T_big {a i : ℕ} (hi : i + 3 ≤ a) (j : ℕ) : T a i j = (2 * a - 1 - i) - j := by
  unfold T
  rw [if_pos hi]

theorem T_p1 {a i : ℕ} (hi : i + 2 = a) (j : ℕ) : T a i j = pi1 a j := by
  unfold T
  rw [if_neg (by omega), if_pos hi]

theorem T_p2 {a i : ℕ} (hi : i + 1 = a) (j : ℕ) : T a i j = pi2 a j := by
  unfold T
  rw [if_neg (by omega), if_neg (by omega), if_pos hi]

theorem T_one {a i : ℕ} (hi : i = a) (j : ℕ) : T a i j = if j = 0 then 1 else 0 := by
  unfold T
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hi]

/-- Every nonempty row of `S1 a` is one of the four described ones. -/
theorem rowLen_cases {a i : ℕ} (ha : 3 ≤ a)
    (hz : rowLen ((S1 a : List ℕ) : Multiset ℕ) i ≠ 0) :
    i + 3 ≤ a ∨ i + 2 = a ∨ i + 1 = a ∨ i = a := by
  by_contra h
  push_neg at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact hz (rowLen_S1_zero ha (by omega))

/-! ### 5. Row conditions -/

theorem row_big {a i : ℕ} (ha : 3 ≤ a) (hi : i + 3 ≤ a) :
    (∀ j < rowLen ((S1 a : List ℕ) : Multiset ℕ) i,
        T a i j ∈ Finset.Icc 1 (rowLen ((S1 a : List ℕ) : Multiset ℕ) i)) ∧
      Set.InjOn (T a i) (Set.Iio (rowLen ((S1 a : List ℕ) : Multiset ℕ) i)) := by
  rw [rowLen_S1_big ha hi]
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [T_big hi j, Finset.mem_Icc]
    omega
  · intro j hj j' hj' he
    rw [T_big hi j, T_big hi j'] at he
    simp only [Set.mem_Iio] at hj hj'
    omega

theorem row_p1 {a i : ℕ} (ha : 3 ≤ a) (hi : i + 2 = a) :
    (∀ j < rowLen ((S1 a : List ℕ) : Multiset ℕ) i,
        T a i j ∈ Finset.Icc 1 (rowLen ((S1 a : List ℕ) : Multiset ℕ) i)) ∧
      Set.InjOn (T a i) (Set.Iio (rowLen ((S1 a : List ℕ) : Multiset ℕ) i)) := by
  rw [rowLen_S1_p1 ha hi]
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [T_p1 hi j, Finset.mem_Icc]
    have := pi1_spec ha hj
    omega
  · intro j hj j' hj' he
    rw [T_p1 hi j, T_p1 hi j'] at he
    simp only [Set.mem_Iio] at hj hj'
    exact pi1_inj ha hj hj' he

theorem row_p2 {a i : ℕ} (ha : 3 ≤ a) (hi : i + 1 = a) :
    (∀ j < rowLen ((S1 a : List ℕ) : Multiset ℕ) i,
        T a i j ∈ Finset.Icc 1 (rowLen ((S1 a : List ℕ) : Multiset ℕ) i)) ∧
      Set.InjOn (T a i) (Set.Iio (rowLen ((S1 a : List ℕ) : Multiset ℕ) i)) := by
  rw [rowLen_S1_p2 ha hi]
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [T_p2 hi j, Finset.mem_Icc]
    have := pi2_spec ha hj
    omega
  · intro j hj j' hj' he
    rw [T_p2 hi j, T_p2 hi j'] at he
    simp only [Set.mem_Iio] at hj hj'
    exact pi2_inj ha hj hj' he

theorem row_one {a i : ℕ} (ha : 3 ≤ a) (hi : i = a) :
    (∀ j < rowLen ((S1 a : List ℕ) : Multiset ℕ) i,
        T a i j ∈ Finset.Icc 1 (rowLen ((S1 a : List ℕ) : Multiset ℕ) i)) ∧
      Set.InjOn (T a i) (Set.Iio (rowLen ((S1 a : List ℕ) : Multiset ℕ) i)) := by
  rw [rowLen_S1_one ha hi]
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [T_one hi j, Finset.mem_Icc]
    by_cases h : j = 0
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  · intro j hj j' hj' he
    rw [T_one hi j, T_one hi j'] at he
    simp only [Set.mem_Iio] at hj hj'
    omega

/-! ### 6. Column conditions

At column `j` the entries are: tail rows `L - j` with `L ≥ a+2` (so `≥ a+2-j`), the two equal
rows with entries `≤ a+1-j`, and possibly the singleton, which only occupies column `0` and
holds `1`, while the equal rows hold `2` and `a ≥ 3` there. -/

theorem col_big_big {a i i' j : ℕ} (ha : 3 ≤ a) (hi : i + 3 ≤ a) (hi' : i' + 3 ≤ a)
    (hne : i ≠ i') (hj : j < rowLen ((S1 a : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((S1 a : List ℕ) : Multiset ℕ) i') : T a i j ≠ T a i' j := by
  rw [rowLen_S1_big ha hi] at hj
  rw [rowLen_S1_big ha hi'] at hj'
  rw [T_big hi j, T_big hi' j]
  omega

theorem col_big_p1 {a i i' j : ℕ} (ha : 3 ≤ a) (hi : i + 3 ≤ a) (hi' : i' + 2 = a)
    (hj : j < rowLen ((S1 a : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((S1 a : List ℕ) : Multiset ℕ) i') : T a i j ≠ T a i' j := by
  rw [T_big hi j, T_p1 hi' j]
  rw [rowLen_S1_big ha hi] at hj
  rw [rowLen_S1_p1 ha hi'] at hj'
  have := pi1_spec ha hj'
  omega

theorem col_big_p2 {a i i' j : ℕ} (ha : 3 ≤ a) (hi : i + 3 ≤ a) (hi' : i' + 1 = a)
    (hj : j < rowLen ((S1 a : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((S1 a : List ℕ) : Multiset ℕ) i') : T a i j ≠ T a i' j := by
  rw [T_big hi j, T_p2 hi' j]
  rw [rowLen_S1_big ha hi] at hj
  rw [rowLen_S1_p2 ha hi'] at hj'
  have := pi2_spec ha hj'
  omega

theorem col_p1_p1 {a i i' j : ℕ} (ha : 3 ≤ a) (hi : i + 2 = a) (hi' : i' + 2 = a)
    (hne : i ≠ i') (hj : j < rowLen ((S1 a : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((S1 a : List ℕ) : Multiset ℕ) i') : T a i j ≠ T a i' j := by
  rw [T_p1 hi j, T_p1 hi' j]
  exact absurd (by omega : i = i') hne

theorem col_p2_p2 {a i i' j : ℕ} (ha : 3 ≤ a) (hi : i + 1 = a) (hi' : i' + 1 = a)
    (hne : i ≠ i') (hj : j < rowLen ((S1 a : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((S1 a : List ℕ) : Multiset ℕ) i') : T a i j ≠ T a i' j := by
  rw [T_p2 hi j, T_p2 hi' j]
  exact absurd (by omega : i = i') hne

theorem col_p1_p2 {a i i' j : ℕ} (ha : 3 ≤ a) (hi : i + 2 = a) (hi' : i' + 1 = a)
    (hj : j < rowLen ((S1 a : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((S1 a : List ℕ) : Multiset ℕ) i') : T a i j ≠ T a i' j := by
  rw [T_p1 hi j, T_p2 hi' j]
  rw [rowLen_S1_p1 ha hi] at hj
  rw [rowLen_S1_p2 ha hi'] at hj'
  exact pi_ne ha hj

theorem col_one_big {a i j : ℕ} (ha : 3 ≤ a) (hi : i + 3 ≤ a)
    (hj : j < rowLen ((S1 a : List ℕ) : Multiset ℕ) i)
    (hj1 : j < rowLen ((S1 a : List ℕ) : Multiset ℕ) a) : T a i j ≠ T a a j := by
  rw [rowLen_S1_big ha hi] at hj
  rw [rowLen_S1_one ha rfl] at hj1
  rw [T_big hi j, T_one rfl j]
  by_cases h : j = 0
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem col_one_p1 {a i j : ℕ} (ha : 3 ≤ a) (hi : i + 2 = a)
    (hj1 : j < rowLen ((S1 a : List ℕ) : Multiset ℕ) a) : T a i j ≠ T a a j := by
  rw [rowLen_S1_one ha rfl] at hj1
  have hj0 : j = 0 := by omega
  subst hj0
  rw [T_p1 hi 0, T_one rfl 0, pi1_zero ha, if_pos rfl]
  omega

theorem col_one_p2 {a i j : ℕ} (ha : 3 ≤ a) (hi : i + 1 = a)
    (hj1 : j < rowLen ((S1 a : List ℕ) : Multiset ℕ) a) : T a i j ≠ T a a j := by
  rw [rowLen_S1_one ha rfl] at hj1
  have hj0 : j = 0 := by omega
  subst hj0
  rw [T_p2 hi 0, T_one rfl 0, pi2_zero ha, if_pos rfl]
  omega

/-! ### 7. The theorem -/

/-- `S(a, {1}) = (2a-1, …, a+2, a, a, 1)` is Latin for every `a ≥ 3`. -/
theorem latin_S1 (a : ℕ) (ha : 3 ≤ a) : IsLatin ((S1 a : List ℕ) : Multiset ℕ) := by
  classical
  refine ⟨T a, ?_, ?_⟩
  · intro i
    by_cases hz : rowLen ((S1 a : List ℕ) : Multiset ℕ) i = 0
    · rw [hz]
      constructor
      · intro j hj; omega
      · intro j hj
        simp only [Set.mem_Iio] at hj
        omega
    · rcases rowLen_cases ha hz with h1 | h2 | h3 | h4
      · exact row_big ha h1
      · exact row_p1 ha h2
      · exact row_p2 ha h3
      · exact row_one ha h4
  · intro i i' j hne hj hj'
    have hz : rowLen ((S1 a : List ℕ) : Multiset ℕ) i ≠ 0 := by
      intro h; rw [h] at hj; omega
    have hz' : rowLen ((S1 a : List ℕ) : Multiset ℕ) i' ≠ 0 := by
      intro h; rw [h] at hj'; omega
    rcases rowLen_cases ha hz with h1 | h2 | h3 | h4 <;>
      rcases rowLen_cases ha hz' with h1' | h2' | h3' | h4'
    · exact col_big_big ha h1 h1' hne hj hj'
    · exact col_big_p1 ha h1 h2' hj hj'
    · exact col_big_p2 ha h1 h3' hj hj'
    · subst h4'; exact col_one_big ha h1 hj hj'
    · exact fun he => col_big_p1 ha h1' h2 hj' hj he.symm
    · exact col_p1_p1 ha h2 h2' hne hj hj'
    · exact col_p1_p2 ha h2 h3' hj hj'
    · subst h4'; exact col_one_p1 ha h2 hj'
    · exact fun he => col_big_p2 ha h1' h3 hj' hj he.symm
    · exact fun he => col_p1_p2 ha h2' h3 hj' hj he.symm
    · exact col_p2_p2 ha h3 h3' hne hj hj'
    · subst h4'; exact col_one_p2 ha h3 hj'
    · subst h4; exact fun he => col_one_big ha h1' hj' hj he.symm
    · subst h4; exact fun he => col_one_p1 ha h2' hj he.symm
    · subst h4; exact fun he => col_one_p2 ha h3' hj he.symm
    · subst h4; subst h4'; exact absurd rfl hne

/-! ### 8. The two residuals and the assembly of the step -/

/-- `R2.H2` with the proved family removed, in the case that the doubled part is the maximum. -/
def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ),
    lam.parts.count a = 2 → (∀ b ≠ a, lam.parts.count b ≤ 1) →
    (∃ b ∈ lam.parts, b < a) →
    IsWide lam.parts →
    (∀ p ∈ lam.parts, p ≤ a) →
    ¬ (3 ≤ a ∧ lam.parts = ((S1 a : List ℕ) : Multiset ℕ)) →
    IsLatin lam.parts

/-- `R2.H2` with the proved family removed, in the case that some part exceeds the doubled
part. -/
def H2 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ),
    lam.parts.count a = 2 → (∀ b ≠ a, lam.parts.count b ≤ 1) →
    (∃ b ∈ lam.parts, b < a) →
    IsWide lam.parts →
    (∃ c ∈ lam.parts, a < c) →
    ¬ (3 ≤ a ∧ lam.parts = ((S1 a : List ℕ) : Multiset ℕ)) →
    IsLatin lam.parts

/-- The step `opg-wide-partition-conjecture.R2.H2` follows from its two residuals, the family
`S1 a = (2a-1, …, a+2, a, a, 1)` (`a >= 3`) being proved Latin in this file. -/
theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2.H2 := by
  intro h1 h2 n lam a hcount huniq hsmall hw
  by_cases hfam : 3 ≤ a ∧ lam.parts = ((S1 a : List ℕ) : Multiset ℕ)
  · obtain ⟨ha3, heq⟩ := hfam
    rw [heq]
    exact latin_S1 a ha3
  · by_cases hmax : ∀ p ∈ lam.parts, p ≤ a
    · exact h1 n lam a hcount huniq hsmall hw hmax hfam
    · push_neg at hmax
      exact h2 n lam a hcount huniq hsmall hw hmax hfam

end OMA.R_opg_wide_partition_conjecture_R2_H2_R6
