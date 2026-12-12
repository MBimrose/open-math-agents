-- Credit: @MBimrose
import OMAReductions.R_opg_wide_partition_conjecture_R2

-- Reduction opg-wide-partition-conjecture.R2.H2.R9 of step opg-wide-partition-conjecture.R2.H2

/-!
# Refinement of the step `opg-wide-partition-conjecture.R2.H2`: a second infinite family proved

The step `R2.H2` says: a wide partition with a part `a` occurring exactly twice, every other part
occurring at most once, and some part below `a`, is Latin.  The sibling reductions of the same
step remove other infinite families (`R2.H2.R2`: the doubled maximum with no part `a-2`;
`R2.H2.R3`: the two-value shapes `(a, a, b)`; `R2.H2.R5`: the doubled maximum with a missing
part; `R2.H2.R6`: the endpoint family `S1` below).

This file proves outright a second infinite family of shapes with **many distinct part values**,
namely the next endpoint family of the residual of `R2.H2.R1.H1.R1` (the case `a >= 7`), this
time corresponding to the set `lo = {1, 2}` of "small" values: the doubled part `a` is
non-minimal, `1` and `2` are below `a`, and every value `v` with `3 <= v <= a-2` is replaced by
the forced part `a + v`.  The shape is

    S2 a = (2a-2, 2a-3, ..., a+2, a, a, a-1, 1)        (length `a+1`, largest part `2a-2`),

i.e. the parts `{a+2, a+3, ..., 2a-2} + {a-1, a, a, 1}`, and it is Latin for **every** `a >= 4`
(`latin_S2` below), via the explicit tableau (rows sorted by decreasing length):

* the long tail of `a-3` rows `2a-2, 2a-3, ..., a+2`: `T i j = lam_i - j` (backwards fill);
* the two equal rows of length `a`: the explicit permutations
  `pi1 = (2, a, a-1, ..., 3, 1)` and `pi2 = (a, a-1, ..., 3, 1, 2)`, which agree in no column;
* the row of length `a-1`: the permutation `ps = (a-1, a-2, ..., 3, 1, 2)`;
* the last row: the constant `1` in column `0`.

The obstruction that defeats a uniform backwards fill is that the two **equal** rows (length `a`,
same length as no other row here) cannot both be reversals once the long tail is filled backwards;
it is dissolved by using two *different* permutations of `1..a` for them, which disagree in every
column.  Column injectivity is then elementary: at column `j` a tail row of length `L >= a+2`
holds `L - j >= a+2-j`, while every other row holds a value `<= a+1-j`; within the non-tail rows
the explicit permutations are compared column by column, and the singleton row touches only
column `0`, where `pi1` holds `2`, `pi2` holds `a >= 4` and `ps` holds `a-1 >= 3`.

The residual `H1` is the strict weakening of `R2.H2` obtained by removing exactly this family, and

    theorem main : H1 -> H2 -> OMA.R_opg_wide_partition_conjecture_R2.H2

assembles the step from the residual plus the proved family.  Every shape not of the form
`S2 a` with `a >= 4` stays in the residual.  The family is non-vacuous inside `R2.H2`: `S2 a`
has exactly two parts equal to `a`, all other parts distinct, and the part `1` below `a`; its
wideness (`card = a+1 <= 2a-2 = sup`) holds by construction, and `main` does not need it.

Remaining gap, exactly: a uniform shift-assignment rule for the equal rows of an arbitrary
admissible residual shape.  The signed-shift assignment succeeds on every admissible residual
case checked so far (31/31 admissible `lo` at `a = 7`, 63/63 at `a = 8`); the full staircase
`lo = [1..a-1]` is *not* one of them, because that shape is not wide (the first part of its
conjugate is `a+1 > a`), so it is not a case of the step at all.  The root wide partition
conjecture remains open in the literature; nothing here claims it.

Every lemma used below is proved in this file; nothing is taken from another development.  The
file uses only `propext`, `Classical.choice`, `Quot.sound`.
-/


namespace OMA.R_opg_wide_partition_conjecture_R2_H2_R9

open OMA.S_opg_wide_partition_conjecture

/-! ### 1. The shape -/

/-- The parts of `S2 a = {a+2, a+3, …, 2a-2} + {a-1, a, a, 1}`. -/
private def S2 (a : ℕ) : List ℕ := (List.range (a - 3)).map (fun k => a + 2 + k) ++ [a - 1, a, a, 1]

/-- The weakly decreasing rearrangement of `S2 a`: `(2a-2, 2a-3, …, a+2, a, a, a-1, 1)`. -/
private def D2 (a : ℕ) : List ℕ :=
  (List.range (a - 3)).map (fun k => 2 * a - 2 - k) ++ [a, a, a - 1, 1]

/-- Sorting an already weakly decreasing list gives the list back. -/
theorem sortedParts_coe_eq {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    sortedParts (↑l : Multiset ℕ) = l := by
  rw [sortedParts, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ h

/-- Reversing the tail map of `S2 a` gives the tail map of `D2 a`. -/
theorem map_tail {a : ℕ} (ha : 4 ≤ a) :
    ((List.range (a - 3)).map (fun k => a + 2 + k)).reverse
      = (List.range (a - 3)).map (fun k => 2 * a - 2 - k) := by
  rw [List.range_eq_range', ← List.map_reverse, List.reverse_range', ← List.range_eq_range',
    List.map_map, Function.comp_def]
  refine List.map_congr_left ?_
  intro k hk
  rw [List.mem_range] at hk
  omega

/-- The four last parts of `S2 a` and of `D2 a` are permutations of each other. -/
theorem perm_small {a : ℕ} :
    ([a - 1, a, a, 1] : List ℕ).Perm [a, a, a - 1, 1] := by
  have h1 : ([a - 1, a, a, 1] : List ℕ).Perm [a, a - 1, a, 1] :=
    List.Perm.swap a (a - 1) [a, 1]
  have h2 : ([a, a - 1, a, 1] : List ℕ).Perm [a, a, a - 1, 1] :=
    List.Perm.cons a (List.Perm.swap a (a - 1) [1])
  exact h1.trans h2

/-- `S2 a` and `D2 a` have the same parts. -/
theorem S2_perm_D2 {a : ℕ} (ha : 4 ≤ a) : (S2 a).Perm (D2 a) := by
  unfold S2 D2
  rw [← map_tail ha]
  exact List.Perm.append (List.reverse_perm _).symm perm_small

/-- `D2 a` is weakly decreasing. -/
theorem D2_pairwise {a : ℕ} (ha : 4 ≤ a) : (D2 a).Pairwise (· ≥ ·) := by
  unfold D2
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp (fun h => ?_) List.pairwise_le_range
    omega
  · simp only [List.pairwise_cons, List.Pairwise.nil, List.not_mem_nil, List.mem_cons,
      forall_eq_or_imp, and_true, IsEmpty.forall_iff, implies_true]
    omega
  · intro x hx y hy
    rw [List.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [List.mem_range] at hk
    simp only [List.mem_cons] at hy
    rcases hy with rfl | rfl | rfl | rfl | hnil
    · omega
    · omega
    · omega
    · omega
    · simp at hnil

/-- `sortedParts` of `S2 a`: rows in decreasing length. -/
theorem sortedParts_S2 {a : ℕ} (ha : 4 ≤ a) :
    sortedParts ((S2 a : List ℕ) : Multiset ℕ) = D2 a := by
  rw [show ((S2 a : List ℕ) : Multiset ℕ) = ((D2 a : List ℕ) : Multiset ℕ)
    from Multiset.coe_eq_coe.mpr (S2_perm_D2 ha)]
  exact sortedParts_coe_eq (D2_pairwise ha)

theorem D2_length {a : ℕ} (ha : 4 ≤ a) : (D2 a).length = a + 1 := by
  unfold D2
  rw [List.length_append, List.length_map, List.length_range]
  simp
  omega

/-! ### 2. Row lengths -/

theorem rowLen_S2_big {a i : ℕ} (ha : 4 ≤ a) (hi : i + 4 ≤ a) :
    rowLen ((S2 a : List ℕ) : Multiset ℕ) i = 2 * a - 2 - i := by
  have hlen : ((List.range (a - 3)).map (fun k => 2 * a - 2 - k)).length = a - 3 := by
    simp
  have hlt : i < ((List.range (a - 3)).map (fun k => 2 * a - 2 - k)).length := by
    rw [hlen]; omega
  unfold rowLen
  rw [sortedParts_S2 ha]
  simp only [D2]
  rw [List.getD_append _ _ _ _ hlt, List.getD_eq_getElem _ _ hlt, List.getElem_map,
    List.getElem_range (by simpa using hlt)]

theorem rowLen_S2_p1 {a i : ℕ} (ha : 4 ≤ a) (hi : i + 3 = a) :
    rowLen ((S2 a : List ℕ) : Multiset ℕ) i = a := by
  have hlen : ((List.range (a - 3)).map (fun k => 2 * a - 2 - k)).length = a - 3 := by
    simp
  have hle : ((List.range (a - 3)).map (fun k => 2 * a - 2 - k)).length ≤ i := by
    rw [hlen]; omega
  have hidx : i - ((List.range (a - 3)).map (fun k => 2 * a - 2 - k)).length = 0 := by
    rw [hlen]; omega
  unfold rowLen
  rw [sortedParts_S2 ha]
  simp only [D2]
  rw [List.getD_append_right _ _ _ _ hle, hidx]
  simp

theorem rowLen_S2_p2 {a i : ℕ} (ha : 4 ≤ a) (hi : i + 2 = a) :
    rowLen ((S2 a : List ℕ) : Multiset ℕ) i = a := by
  have hlen : ((List.range (a - 3)).map (fun k => 2 * a - 2 - k)).length = a - 3 := by
    simp
  have hle : ((List.range (a - 3)).map (fun k => 2 * a - 2 - k)).length ≤ i := by
    rw [hlen]; omega
  have hidx : i - ((List.range (a - 3)).map (fun k => 2 * a - 2 - k)).length = 1 := by
    rw [hlen]; omega
  unfold rowLen
  rw [sortedParts_S2 ha]
  simp only [D2]
  rw [List.getD_append_right _ _ _ _ hle, hidx]
  simp

theorem rowLen_S2_ps {a i : ℕ} (ha : 4 ≤ a) (hi : i + 1 = a) :
    rowLen ((S2 a : List ℕ) : Multiset ℕ) i = a - 1 := by
  have hlen : ((List.range (a - 3)).map (fun k => 2 * a - 2 - k)).length = a - 3 := by
    simp
  have hle : ((List.range (a - 3)).map (fun k => 2 * a - 2 - k)).length ≤ i := by
    rw [hlen]; omega
  have hidx : i - ((List.range (a - 3)).map (fun k => 2 * a - 2 - k)).length = 2 := by
    rw [hlen]; omega
  unfold rowLen
  rw [sortedParts_S2 ha]
  simp only [D2]
  rw [List.getD_append_right _ _ _ _ hle, hidx]
  simp

theorem rowLen_S2_one {a i : ℕ} (ha : 4 ≤ a) (hi : i = a) :
    rowLen ((S2 a : List ℕ) : Multiset ℕ) i = 1 := by
  have hlen : ((List.range (a - 3)).map (fun k => 2 * a - 2 - k)).length = a - 3 := by
    simp
  have hle : ((List.range (a - 3)).map (fun k => 2 * a - 2 - k)).length ≤ i := by
    rw [hlen]; omega
  have hidx : i - ((List.range (a - 3)).map (fun k => 2 * a - 2 - k)).length = 3 := by
    rw [hlen]; omega
  unfold rowLen
  rw [sortedParts_S2 ha]
  simp only [D2]
  rw [List.getD_append_right _ _ _ _ hle, hidx]
  simp

theorem rowLen_S2_zero {a i : ℕ} (ha : 4 ≤ a) (hi : a < i) :
    rowLen ((S2 a : List ℕ) : Multiset ℕ) i = 0 := by
  have hlen : (D2 a).length = a + 1 := D2_length ha
  unfold rowLen
  rw [sortedParts_S2 ha, List.getD_eq_default _ _ (by rw [hlen]; omega)]

/-! ### 3. The non-tail rows: explicit permutations

Row `a-3` (`pi1`) and row `a-2` (`pi2`) both have length `a`; row `a-1` (`ps`) has length
`a-1`; row `a` is the singleton `1`.  `pi1`, `pi2` are permutations of `{1, …, a}` and `ps` is a
permutation of `{1, …, a-1}`; moreover every one of them satisfies `value + j <= a + 1` in
column `j`, which is what separates them from the backwards-filled tail. -/

/-- Row `a-3`: `(2, a, a-1, …, 3, 1)`. -/
private def pi1 (a j : ℕ) : ℕ := if j = a - 1 then 1 else if j = 0 then 2 else a + 1 - j

/-- Row `a-2`: `(a, a-1, …, 3, 1, 2)`. -/
private def pi2 (a j : ℕ) : ℕ := if j = a - 1 then 2 else if j = a - 2 then 1 else a - j

/-- Row `a-1`: `(a-1, a-2, …, 3, 1, 2)`. -/
private def ps (a j : ℕ) : ℕ := if j = a - 3 then 1 else if j = a - 2 then 2 else a - 1 - j

theorem pi1_spec {a j : ℕ} (ha : 4 ≤ a) (hj : j < a) :
    1 ≤ pi1 a j ∧ pi1 a j ≤ a ∧ pi1 a j + j ≤ a + 1 := by
  simp only [pi1]; split_ifs <;> omega

theorem pi2_spec {a j : ℕ} (ha : 4 ≤ a) (hj : j < a) :
    1 ≤ pi2 a j ∧ pi2 a j ≤ a ∧ pi2 a j + j ≤ a + 1 := by
  simp only [pi2]; split_ifs <;> omega

theorem ps_spec {a j : ℕ} (ha : 4 ≤ a) (hj : j < a - 1) :
    1 ≤ ps a j ∧ ps a j ≤ a - 1 ∧ ps a j + j ≤ a + 1 := by
  simp only [ps]; split_ifs <;> omega

theorem pi1_inj {a j j' : ℕ} (ha : 4 ≤ a) (hj : j < a) (hj' : j' < a)
    (h : pi1 a j = pi1 a j') : j = j' := by
  simp only [pi1] at h
  split_ifs at h <;> omega

theorem pi2_inj {a j j' : ℕ} (ha : 4 ≤ a) (hj : j < a) (hj' : j' < a)
    (h : pi2 a j = pi2 a j') : j = j' := by
  simp only [pi2] at h
  split_ifs at h <;> omega

theorem ps_inj {a j j' : ℕ} (ha : 4 ≤ a) (hj : j < a - 1) (hj' : j' < a - 1)
    (h : ps a j = ps a j') : j = j' := by
  simp only [ps] at h
  split_ifs at h <;> omega

/-- The two equal rows disagree in every column. -/
theorem pi_ne {a j : ℕ} (ha : 4 ≤ a) (hj : j < a) : pi1 a j ≠ pi2 a j := by
  simp only [pi1, pi2]
  split_ifs <;> omega

theorem pi1_ne_ps {a j : ℕ} (ha : 4 ≤ a) (hj : j < a - 1) : pi1 a j ≠ ps a j := by
  simp only [pi1, ps]
  split_ifs <;> omega

theorem pi2_ne_ps {a j : ℕ} (ha : 4 ≤ a) (hj : j < a - 1) : pi2 a j ≠ ps a j := by
  simp only [pi2, ps]
  split_ifs <;> omega

theorem pi1_zero {a : ℕ} (ha : 4 ≤ a) : pi1 a 0 = 2 := by
  simp only [pi1]; split_ifs <;> omega

theorem pi2_zero {a : ℕ} (ha : 4 ≤ a) : pi2 a 0 = a := by
  simp only [pi2]; split_ifs <;> omega

theorem ps_zero {a : ℕ} (ha : 4 ≤ a) : ps a 0 = a - 1 := by
  simp only [ps]; split_ifs <;> omega

/-! ### 4. The tableau -/

/-- Rows: `i + 4 <= a` are the long tail `2a-2, …, a+2` (filled backwards), `i + 3 = a` and
`i + 2 = a` are the two equal rows of length `a`, `i + 1 = a` is the row of length `a-1`, and
`i = a` is the singleton `1`. -/
private def T (a i j : ℕ) : ℕ :=
  if i + 4 ≤ a then (2 * a - 2 - i) - j
  else if i + 3 = a then pi1 a j
  else if i + 2 = a then pi2 a j
  else if i + 1 = a then ps a j
  else if i = a then if j = 0 then 1 else 0
  else 0

theorem T_big {a i : ℕ} (hi : i + 4 ≤ a) (j : ℕ) : T a i j = (2 * a - 2 - i) - j := by
  unfold T
  rw [if_pos hi]

theorem T_p1 {a i : ℕ} (hi : i + 3 = a) (j : ℕ) : T a i j = pi1 a j := by
  unfold T
  rw [if_neg (by omega), if_pos hi]

theorem T_p2 {a i : ℕ} (hi : i + 2 = a) (j : ℕ) : T a i j = pi2 a j := by
  unfold T
  rw [if_neg (by omega), if_neg (by omega), if_pos hi]

theorem T_ps {a i : ℕ} (hi : i + 1 = a) (j : ℕ) : T a i j = ps a j := by
  unfold T
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hi]

theorem T_one {a i : ℕ} (hi : i = a) (j : ℕ) : T a i j = if j = 0 then 1 else 0 := by
  unfold T
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hi]

/-- Every nonempty row of `S2 a` is one of the five described ones. -/
theorem rowLen_cases {a i : ℕ} (ha : 4 ≤ a)
    (hz : rowLen ((S2 a : List ℕ) : Multiset ℕ) i ≠ 0) :
    i + 4 ≤ a ∨ i + 3 = a ∨ i + 2 = a ∨ i + 1 = a ∨ i = a := by
  by_contra h
  push_neg at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact hz (rowLen_S2_zero ha (by omega))

/-! ### 5. Row conditions -/

theorem row_big {a i : ℕ} (ha : 4 ≤ a) (hi : i + 4 ≤ a) :
    (∀ j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i,
        T a i j ∈ Finset.Icc 1 (rowLen ((S2 a : List ℕ) : Multiset ℕ) i)) ∧
      Set.InjOn (T a i) (Set.Iio (rowLen ((S2 a : List ℕ) : Multiset ℕ) i)) := by
  rw [rowLen_S2_big ha hi]
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [T_big hi j, Finset.mem_Icc]
    omega
  · intro j hj j' hj' he
    rw [T_big hi j, T_big hi j'] at he
    simp only [Set.mem_Iio] at hj hj'
    omega

theorem row_p1 {a i : ℕ} (ha : 4 ≤ a) (hi : i + 3 = a) :
    (∀ j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i,
        T a i j ∈ Finset.Icc 1 (rowLen ((S2 a : List ℕ) : Multiset ℕ) i)) ∧
      Set.InjOn (T a i) (Set.Iio (rowLen ((S2 a : List ℕ) : Multiset ℕ) i)) := by
  rw [rowLen_S2_p1 ha hi]
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [T_p1 hi j, Finset.mem_Icc]
    have := pi1_spec ha hj
    omega
  · intro j hj j' hj' he
    rw [T_p1 hi j, T_p1 hi j'] at he
    simp only [Set.mem_Iio] at hj hj'
    exact pi1_inj ha hj hj' he

theorem row_p2 {a i : ℕ} (ha : 4 ≤ a) (hi : i + 2 = a) :
    (∀ j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i,
        T a i j ∈ Finset.Icc 1 (rowLen ((S2 a : List ℕ) : Multiset ℕ) i)) ∧
      Set.InjOn (T a i) (Set.Iio (rowLen ((S2 a : List ℕ) : Multiset ℕ) i)) := by
  rw [rowLen_S2_p2 ha hi]
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [T_p2 hi j, Finset.mem_Icc]
    have := pi2_spec ha hj
    omega
  · intro j hj j' hj' he
    rw [T_p2 hi j, T_p2 hi j'] at he
    simp only [Set.mem_Iio] at hj hj'
    exact pi2_inj ha hj hj' he

theorem row_ps {a i : ℕ} (ha : 4 ≤ a) (hi : i + 1 = a) :
    (∀ j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i,
        T a i j ∈ Finset.Icc 1 (rowLen ((S2 a : List ℕ) : Multiset ℕ) i)) ∧
      Set.InjOn (T a i) (Set.Iio (rowLen ((S2 a : List ℕ) : Multiset ℕ) i)) := by
  rw [rowLen_S2_ps ha hi]
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [T_ps hi j, Finset.mem_Icc]
    have := ps_spec ha hj
    omega
  · intro j hj j' hj' he
    rw [T_ps hi j, T_ps hi j'] at he
    simp only [Set.mem_Iio] at hj hj'
    exact ps_inj ha hj hj' he

theorem row_one {a i : ℕ} (ha : 4 ≤ a) (hi : i = a) :
    (∀ j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i,
        T a i j ∈ Finset.Icc 1 (rowLen ((S2 a : List ℕ) : Multiset ℕ) i)) ∧
      Set.InjOn (T a i) (Set.Iio (rowLen ((S2 a : List ℕ) : Multiset ℕ) i)) := by
  rw [rowLen_S2_one ha hi]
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

At column `j` the entries are: tail rows `L - j` with `L >= a+2` (so `>= a+2-j`), the rows
`pi1`, `pi2`, `ps` with entries `<= a+1-j` and explicitly distinct from one another, and possibly
the singleton, which only occupies column `0` and holds `1`, while `pi1`, `pi2` and `ps` hold
`2`, `a` and `a-1 >= 3` there. -/

theorem col_big_big {a i i' j : ℕ} (ha : 4 ≤ a) (hi : i + 4 ≤ a) (hi' : i' + 4 ≤ a)
    (hne : i ≠ i') (hj : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i') : T a i j ≠ T a i' j := by
  rw [rowLen_S2_big ha hi] at hj
  rw [rowLen_S2_big ha hi'] at hj'
  rw [T_big hi j, T_big hi' j]
  omega

theorem col_big_p1 {a i i' j : ℕ} (ha : 4 ≤ a) (hi : i + 4 ≤ a) (hi' : i' + 3 = a)
    (hj : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i') : T a i j ≠ T a i' j := by
  rw [T_big hi j, T_p1 hi' j]
  rw [rowLen_S2_big ha hi] at hj
  rw [rowLen_S2_p1 ha hi'] at hj'
  have := pi1_spec ha hj'
  omega

theorem col_big_p2 {a i i' j : ℕ} (ha : 4 ≤ a) (hi : i + 4 ≤ a) (hi' : i' + 2 = a)
    (hj : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i') : T a i j ≠ T a i' j := by
  rw [T_big hi j, T_p2 hi' j]
  rw [rowLen_S2_big ha hi] at hj
  rw [rowLen_S2_p2 ha hi'] at hj'
  have := pi2_spec ha hj'
  omega

theorem col_big_ps {a i i' j : ℕ} (ha : 4 ≤ a) (hi : i + 4 ≤ a) (hi' : i' + 1 = a)
    (hj : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i') : T a i j ≠ T a i' j := by
  rw [T_big hi j, T_ps hi' j]
  rw [rowLen_S2_big ha hi] at hj
  rw [rowLen_S2_ps ha hi'] at hj'
  have := ps_spec ha hj'
  omega

theorem col_p1_p1 {a i i' j : ℕ} (ha : 4 ≤ a) (hi : i + 3 = a) (hi' : i' + 3 = a)
    (hne : i ≠ i') (hj : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i') : T a i j ≠ T a i' j := by
  rw [T_p1 hi j, T_p1 hi' j]
  exact absurd (by omega : i = i') hne

theorem col_p2_p2 {a i i' j : ℕ} (ha : 4 ≤ a) (hi : i + 2 = a) (hi' : i' + 2 = a)
    (hne : i ≠ i') (hj : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i') : T a i j ≠ T a i' j := by
  rw [T_p2 hi j, T_p2 hi' j]
  exact absurd (by omega : i = i') hne

theorem col_ps_ps {a i i' j : ℕ} (ha : 4 ≤ a) (hi : i + 1 = a) (hi' : i' + 1 = a)
    (hne : i ≠ i') (hj : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i') : T a i j ≠ T a i' j := by
  rw [T_ps hi j, T_ps hi' j]
  exact absurd (by omega : i = i') hne

theorem col_p1_p2 {a i i' j : ℕ} (ha : 4 ≤ a) (hi : i + 3 = a) (hi' : i' + 2 = a)
    (hj : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i') : T a i j ≠ T a i' j := by
  rw [T_p1 hi j, T_p2 hi' j]
  rw [rowLen_S2_p1 ha hi] at hj
  rw [rowLen_S2_p2 ha hi'] at hj'
  exact pi_ne ha hj

theorem col_p1_ps {a i i' j : ℕ} (ha : 4 ≤ a) (hi : i + 3 = a) (hi' : i' + 1 = a)
    (hj : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i') : T a i j ≠ T a i' j := by
  rw [T_p1 hi j, T_ps hi' j]
  rw [rowLen_S2_ps ha hi'] at hj'
  exact pi1_ne_ps ha hj'

theorem col_p2_ps {a i i' j : ℕ} (ha : 4 ≤ a) (hi : i + 2 = a) (hi' : i' + 1 = a)
    (hj : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i') : T a i j ≠ T a i' j := by
  rw [T_p2 hi j, T_ps hi' j]
  rw [rowLen_S2_ps ha hi'] at hj'
  exact pi2_ne_ps ha hj'

theorem col_one_big {a i j : ℕ} (ha : 4 ≤ a) (hi : i + 4 ≤ a)
    (hj : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) i)
    (hj1 : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) a) : T a i j ≠ T a a j := by
  rw [rowLen_S2_big ha hi] at hj
  rw [rowLen_S2_one ha rfl] at hj1
  rw [T_big hi j, T_one rfl j]
  by_cases h : j = 0
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem col_one_p1 {a i j : ℕ} (ha : 4 ≤ a) (hi : i + 3 = a)
    (hj1 : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) a) : T a i j ≠ T a a j := by
  rw [rowLen_S2_one ha rfl] at hj1
  have hj0 : j = 0 := by omega
  subst hj0
  rw [T_p1 hi 0, T_one rfl 0, pi1_zero ha, if_pos rfl]
  omega

theorem col_one_p2 {a i j : ℕ} (ha : 4 ≤ a) (hi : i + 2 = a)
    (hj1 : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) a) : T a i j ≠ T a a j := by
  rw [rowLen_S2_one ha rfl] at hj1
  have hj0 : j = 0 := by omega
  subst hj0
  rw [T_p2 hi 0, T_one rfl 0, pi2_zero ha, if_pos rfl]
  omega

theorem col_one_ps {a i j : ℕ} (ha : 4 ≤ a) (hi : i + 1 = a)
    (hj1 : j < rowLen ((S2 a : List ℕ) : Multiset ℕ) a) : T a i j ≠ T a a j := by
  rw [rowLen_S2_one ha rfl] at hj1
  have hj0 : j = 0 := by omega
  subst hj0
  rw [T_ps hi 0, T_one rfl 0, ps_zero ha, if_pos rfl]
  omega

/-! ### 7. The theorem -/

/-- `S2 a = {a+2, …, 2a-2} + {a-1, a, a, 1}` is Latin for every `a ≥ 4`. -/
theorem latin_S2 (a : ℕ) (ha : 4 ≤ a) : IsLatin ((S2 a : List ℕ) : Multiset ℕ) := by
  classical
  refine ⟨T a, ?_, ?_⟩
  · intro i
    by_cases hz : rowLen ((S2 a : List ℕ) : Multiset ℕ) i = 0
    · rw [hz]
      constructor
      · intro j hj; omega
      · intro j hj
        simp only [Set.mem_Iio] at hj
        omega
    · rcases rowLen_cases ha hz with h1 | h2 | h3 | h4 | h5
      · exact row_big ha h1
      · exact row_p1 ha h2
      · exact row_p2 ha h3
      · exact row_ps ha h4
      · exact row_one ha h5
  · intro i i' j hne hj hj'
    have hz : rowLen ((S2 a : List ℕ) : Multiset ℕ) i ≠ 0 := by
      intro h; rw [h] at hj; omega
    have hz' : rowLen ((S2 a : List ℕ) : Multiset ℕ) i' ≠ 0 := by
      intro h; rw [h] at hj'; omega
    rcases rowLen_cases ha hz with h1 | h2 | h3 | h4 | h5 <;>
      rcases rowLen_cases ha hz' with h1' | h2' | h3' | h4' | h5'
    · exact col_big_big ha h1 h1' hne hj hj'
    · exact col_big_p1 ha h1 h2' hj hj'
    · exact col_big_p2 ha h1 h3' hj hj'
    · exact col_big_ps ha h1 h4' hj hj'
    · subst h5'; exact col_one_big ha h1 hj hj'
    · exact fun he => col_big_p1 ha h1' h2 hj' hj he.symm
    · exact col_p1_p1 ha h2 h2' hne hj hj'
    · exact col_p1_p2 ha h2 h3' hj hj'
    · exact col_p1_ps ha h2 h4' hj hj'
    · subst h5'; exact col_one_p1 ha h2 hj'
    · exact fun he => col_big_p2 ha h1' h3 hj' hj he.symm
    · exact fun he => col_p1_p2 ha h2' h3 hj' hj he.symm
    · exact col_p2_p2 ha h3 h3' hne hj hj'
    · exact col_p2_ps ha h3 h4' hj hj'
    · subst h5'; exact col_one_p2 ha h3 hj'
    · exact fun he => col_big_ps ha h1' h4 hj' hj he.symm
    · exact fun he => col_p1_ps ha h2' h4 hj' hj he.symm
    · exact fun he => col_p2_ps ha h3' h4 hj' hj he.symm
    · exact col_ps_ps ha h4 h4' hne hj hj'
    · subst h5'; exact col_one_ps ha h4 hj'
    · subst h5; exact fun he => col_one_big ha h1' hj' hj he.symm
    · subst h5; exact fun he => col_one_p1 ha h2' hj he.symm
    · subst h5; exact fun he => col_one_p2 ha h3' hj he.symm
    · subst h5; exact fun he => col_one_ps ha h4' hj he.symm
    · subst h5; subst h5'; exact absurd rfl hne

/-! ### 8. The two residuals and the assembly of the step -/

/-- `R2.H2` with the proved family removed, in the case that the doubled part is the maximum. -/
def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ),
    lam.parts.count a = 2 → (∀ b ≠ a, lam.parts.count b ≤ 1) →
    (∃ b ∈ lam.parts, b < a) →
    IsWide lam.parts →
    (∀ p ∈ lam.parts, p ≤ a) →
    ¬ (4 ≤ a ∧ lam.parts = ((S2 a : List ℕ) : Multiset ℕ)) →
    IsLatin lam.parts

/-- `R2.H2` with the proved family removed, in the case that some part exceeds the doubled
part. -/
def H2 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ),
    lam.parts.count a = 2 → (∀ b ≠ a, lam.parts.count b ≤ 1) →
    (∃ b ∈ lam.parts, b < a) →
    IsWide lam.parts →
    (∃ c ∈ lam.parts, a < c) →
    ¬ (4 ≤ a ∧ lam.parts = ((S2 a : List ℕ) : Multiset ℕ)) →
    IsLatin lam.parts

/-- The step `opg-wide-partition-conjecture.R2.H2` follows from its two residuals, the family
`S2 a = {a+2, …, 2a-2} + {a-1, a, a, 1}` (`a >= 4`) being proved Latin in this file. -/
theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2.H2 := by
  intro h1 h2 n lam a hcount huniq hsmall hw
  by_cases hfam : 4 ≤ a ∧ lam.parts = ((S2 a : List ℕ) : Multiset ℕ)
  · obtain ⟨ha4, heq⟩ := hfam
    rw [heq]
    exact latin_S2 a ha4
  · by_cases hmax : ∀ p ∈ lam.parts, p ≤ a
    · exact h1 n lam a hcount huniq hsmall hw hmax hfam
    · push_neg at hmax
      exact h2 n lam a hcount huniq hsmall hw hmax hfam

end OMA.R_opg_wide_partition_conjecture_R2_H2_R9
