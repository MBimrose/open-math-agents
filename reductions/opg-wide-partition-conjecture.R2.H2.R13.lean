-- Credit: @MBimrose
import OMAReductions.R_opg_wide_partition_conjecture_R2

-- Reduction opg-wide-partition-conjecture.R2.H2.R13 of step opg-wide-partition-conjecture.R2.H2

/-!
# Refinement of the step `opg-wide-partition-conjecture.R2.H2`: a large infinite family proved

The step `R2.H2` says: a wide partition with a part `a` occurring exactly twice, every other part
occurring at most once, and some part below `a`, is Latin.  The sibling reductions of the same step
remove other infinite families (`R2.H2.R2`: the doubled maximum with no part `a-2`; `R2.H2.R3`:
the two-value shapes `(a, a, b)`; `R2.H2.R5`: the doubled maximum with a missing part;
`R2.H2.R6`: the endpoint family with `lo = {1}`; `R2.H2.R9`: the endpoint family with
`lo = {1, a-1}`).

This file proves outright a whole infinite family of shapes with **many distinct part values**.
For every `a >= 5` and every strictly decreasing list `w` of natural numbers with `1` in `w`, `2`
not in `w`, and every `x` in `w` satisfying `x <= a-2`, the shape is

    SW a w = (2a-1, 2a-2, ..., a+2, a, a) ++ w,

i.e. the long tail `2a-1, 2a-2, ..., a+2` of `a-2` rows, then two equal rows of length `a`, then
the short rows whose lengths are the entries of `w`.  There are `2^(a-4)` such shapes for each
`a >= 5` (any subset of `{3, ..., a-2}` together with `1`), and every one of them is Latin
(`latin_SW` below), via the explicit tableau (rows indexed by decreasing part length):

* for `i < a-2` (the long tail): `T i j = (2*a-1-i) - j`, a backwards fill;
* for `i = a-2`: `pi1 j = if j = a-1 then 1 else if j = 0 then 2 else a+1-j`,
  the permutation `(2, a, a-1, ..., 3, 1)` of `1..a`;
* for `i = a-1`: `pi2 j = if j = a-1 then 2 else if j = a-2 then 1 else a-j`,
  the permutation `(a, a-1, ..., 3, 1, 2)` of `1..a`;
* for `i >= a`: `T i j = (w.getD (i-a) 0) - j`, a backwards fill of the short row of length
  `w.getD (i-a) 0`.

The obstruction that defeats a uniform backwards fill is the two **equal** rows: once the long tail
is filled backwards, both equal rows would have to be the reversal `a - j`, and then they would
agree in every column.  It is dissolved exactly by using two *different* permutations of `1..a` for
the equal rows which disagree in every column.  Column injectivity is then elementary: at column
`j` a tail row of length `L >= a+2` holds `L - j >= a+2-j`, while `pi1` and `pi2` hold a value
`<= a+1-j`; a short row of length `v <= a-2` reaches only columns `j <= a-3` and holds `v - j`,
which differs from `L-j` (as `v < L`) and from `pi1 j`, `pi2 j` (as `v` is neither `a+1` nor `a`,
and `pi1 j = 2` only at column `0`, where `v` is not `2` since `2` is not in `w`); two short rows
are distinct because the entries of `w` are strictly decreasing.  The hypotheses are exactly what
the construction needs: a short row must avoid placing `2` in column `0` (whence `2` not in `w`),
and a short row of length `>= a-1` would collide with `pi2`, so `w` stops at `a-2` (that boundary
case is precisely the family of `R2.H2.R9`, with its own tableau).

The relation to the sibling files is factual: `R2.H2.R6` proves the family `lo = {1}` (there
`w = [1]`, the shape `(2a-1, ..., a+2, a, a, 1)`); `R2.H2.R9` proves the family `lo = {1, a-1}`
(a different shape and a different tableau).  This file proves every `lo` with `1` in `lo`, `2`
not in `lo`, and `lo` contained in `[1, a-2]`; among the sibling endpoint families it contains
only the `R2.H2.R6` case `w = [1]`, and it meets, but does not contain, the `R2.H2.R9` boundary
`w = [a-1, 1]` (since `a-1` is excluded).

The members of the family are wide by direct measurement, not by proof here: the script
`sw_wide.py` (on the lane branch; `python3 sw_wide.py`) enumerates all admissible `w` for
`a = 5, ..., 12` -- 510 shapes -- and finds no non-wide one; it is exhaustive over all
submultisets `mu` for every shape with at most 16 parts (which covers all `w` at `a <= 9`, all `w`
with `|w| <= 3` at `a = 10, ..., 12`, and all `w` with `|w| <= 6` at `a = 10`) and uses a
targeted plus random search for the rest.  Neither `latin_SW` nor `main` uses wideness: `latin_SW` gives the
`IsLatin` statement for the shape alone, and `main` obtains `IsWide lam.parts` from its own
hypothesis.  The honest reading is that every shape of this family is wide in fact, so every shape
the residuals keep is a genuine case of the step; it is not asserted as a theorem of this file.
(One can see the wideness of `SW a w` from `card = a + |w| <= 2a - 1 = sup` together with the
measured prefix comparison, but that too is only measured here.)

The two residuals `H1` and `H2` are the strict weakenings of `R2.H2` obtained by removing exactly
this family, and

    theorem main : H1 -> H2 -> OMA.R_opg_wide_partition_conjecture_R2.H2

assembles the step from the two residuals plus the proved family.  Every shape not of the form
`SW a w` with `a >= 5` stays in the residuals.  The root wide partition conjecture remains open in
the literature; nothing here claims it.

What is honestly left in the step after this file: an admissible `lo` containing `2` (or
containing `a-1` together with other large parts, the boundary handled by `R2.H2.R9`), or an
arbitrary `lo` mixing both.  There the two equal rows need a derangement that the backwards
framework cannot supply, while the per-row signed-cyclic-shift assignment finds one on every case
checked (15/15 at `a = 6`, 31/31 at `a = 7`, 63/63 at `a = 8`, over admissible cases); no uniform
rule is proved.

Every lemma used below is proved in this file; nothing is taken from another development.  The
file uses only `propext`, `Classical.choice`, `Quot.sound`.
-/


namespace OMA.R_opg_wide_partition_conjecture_R2_H2_R13

open OMA.S_opg_wide_partition_conjecture

/-! ### 1. The family of shapes -/

/-- The parts of `SW a w = (2a-1, 2a-2, …, a+2, a, a) ++ w`, already in weakly decreasing order
under the family hypotheses. -/
private def SW (a : ℕ) (w : List ℕ) : List ℕ :=
  (List.range (a - 2)).map (fun k => 2 * a - 1 - k) ++ [a, a] ++ w

/-- Sorting an already weakly decreasing list gives the list back. -/
theorem sortedParts_coe_eq {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    sortedParts (↑l : Multiset ℕ) = l := by
  rw [sortedParts, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ h

/-- `SW a w` is weakly decreasing when `w` decreases strictly, stays at most `a-2`, and `a >= 5`. -/
theorem SW_pairwise {a : ℕ} {w : List ℕ} (ha : 5 ≤ a)
    (hw : w.Pairwise (· > ·)) (hle : ∀ x ∈ w, x ≤ a - 2) :
    (SW a w).Pairwise (· ≥ ·) := by
  unfold SW
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp (fun h => ?_) List.pairwise_le_range
      omega
    · simp
    · intro x hx y hy
      rw [List.mem_map] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      rw [List.mem_range] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> omega
  · exact hw.imp (fun h => le_of_lt h)
  · intro x hx y hy
    rw [List.mem_append] at hx
    have hy' := hle y hy
    rcases hx with hx | hx
    · rw [List.mem_map] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      rw [List.mem_range] at hk
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega

/-- `sortedParts` of `SW a w`. -/
theorem sortedParts_SW {a : ℕ} {w : List ℕ} (ha : 5 ≤ a)
    (hw : w.Pairwise (· > ·)) (hle : ∀ x ∈ w, x ≤ a - 2) :
    sortedParts ((SW a w : List ℕ) : Multiset ℕ) = SW a w :=
  sortedParts_coe_eq (SW_pairwise ha hw hle)

/-! ### 2. Helpers for the short rows -/

/-- A strictly decreasing list has distinct entries, in the form needed for two short rows. -/
theorem getElem_inj_of_gt {w : List ℕ} (hw : w.Pairwise (· > ·))
    {i j : ℕ} (hi : i < w.length) (hj : j < w.length) (h : w[i] = w[j]) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have hc := (List.pairwise_iff_getElem.mp hw) i j hi hj hlt
    omega
  · exact heq
  · have hc := (List.pairwise_iff_getElem.mp hw) j i hj hi hgt
    omega

/-- A nonzero `getD` entry sits at a valid index. -/
theorem getD_ne_zero_lt {w : List ℕ} {k : ℕ} (h : w.getD k 0 ≠ 0) : k < w.length := by
  by_contra hk
  exact h (List.getD_eq_default _ _ (by omega))

/-- A nonzero `getD` entry is a member of the list. -/
theorem getD_mem {w : List ℕ} {k : ℕ} (h : w.getD k 0 ≠ 0) : w.getD k 0 ∈ w := by
  rw [List.getD_eq_getElem w 0 (getD_ne_zero_lt h)]
  exact List.getElem_mem _

/-! ### 3. The two equal rows: explicit permutations `pi1`, `pi2` of `{1, …, a}` -/

/-- Row `a-2`: `(2, a, a-1, …, 3, 1)`. -/
private def pi1 (a j : ℕ) : ℕ := if j = a - 1 then 1 else if j = 0 then 2 else a + 1 - j

/-- Row `a-1`: `(a, a-1, …, 3, 1, 2)`. -/
private def pi2 (a j : ℕ) : ℕ := if j = a - 1 then 2 else if j = a - 2 then 1 else a - j

theorem pi1_spec {a j : ℕ} (ha : 5 ≤ a) (hj : j < a) :
    1 ≤ pi1 a j ∧ pi1 a j ≤ a ∧ pi1 a j + j ≤ a + 1 := by
  simp only [pi1]; split_ifs <;> omega

theorem pi2_spec {a j : ℕ} (ha : 5 ≤ a) (hj : j < a) :
    1 ≤ pi2 a j ∧ pi2 a j ≤ a ∧ pi2 a j + j ≤ a + 1 := by
  simp only [pi2]; split_ifs <;> omega

theorem pi1_inj {a j j' : ℕ} (ha : 5 ≤ a) (hj : j < a) (hj' : j' < a)
    (h : pi1 a j = pi1 a j') : j = j' := by
  simp only [pi1] at h
  split_ifs at h <;> omega

theorem pi2_inj {a j j' : ℕ} (ha : 5 ≤ a) (hj : j < a) (hj' : j' < a)
    (h : pi2 a j = pi2 a j') : j = j' := by
  simp only [pi2] at h
  split_ifs at h <;> omega

/-- The two equal rows disagree in every column. -/
theorem pi_ne {a j : ℕ} (ha : 5 ≤ a) (hj : j < a) : pi1 a j ≠ pi2 a j := by
  simp only [pi1, pi2]
  split_ifs <;> omega

/-! ### 4. The tableau -/

/-- Rows: `i + 3 <= a` are the long tail `2a-1, …, a+2` (filled backwards), `i + 2 = a` and
`i + 1 = a` are the two equal rows of length `a`, and `i >= a` is the short row of length
`w.getD (i-a) 0`. -/
private def T (a : ℕ) (w : List ℕ) (i j : ℕ) : ℕ :=
  if i + 3 ≤ a then (2 * a - 1 - i) - j
  else if i + 2 = a then pi1 a j
  else if i + 1 = a then pi2 a j
  else (w.getD (i - a) 0) - j

theorem T_big {a : ℕ} {w : List ℕ} {i : ℕ} (hi : i + 3 ≤ a) (j : ℕ) :
    T a w i j = (2 * a - 1 - i) - j := by
  unfold T
  rw [if_pos hi]

theorem T_p1 {a : ℕ} {w : List ℕ} {i : ℕ} (hi : i + 2 = a) (j : ℕ) : T a w i j = pi1 a j := by
  unfold T
  rw [if_neg (by omega), if_pos hi]

theorem T_p2 {a : ℕ} {w : List ℕ} {i : ℕ} (hi : i + 1 = a) (j : ℕ) : T a w i j = pi2 a j := by
  unfold T
  rw [if_neg (by omega), if_neg (by omega), if_pos hi]

theorem T_short {a : ℕ} {w : List ℕ} {i : ℕ} (_ha : 5 ≤ a) (hi : a ≤ i) (j : ℕ) :
    T a w i j = w.getD (i - a) 0 - j := by
  unfold T
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-! ### 5. Row lengths -/

theorem rowLen_SW_big {a : ℕ} {w : List ℕ} (ha : 5 ≤ a)
    (hw : w.Pairwise (· > ·)) (hle : ∀ x ∈ w, x ≤ a - 2) {i : ℕ} (hi : i + 3 ≤ a) :
    rowLen ((SW a w : List ℕ) : Multiset ℕ) i = 2 * a - 1 - i := by
  have hlen : ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length = a - 2 := by
    simp
  have hlen2 : (((List.range (a - 2)).map (fun k => 2 * a - 1 - k)) ++ [a, a]).length = a := by
    rw [List.length_append, hlen]; simp only [List.length_cons, List.length_nil]; omega
  have hlt1 : i < (((List.range (a - 2)).map (fun k => 2 * a - 1 - k)) ++ [a, a]).length := by
    rw [hlen2]; omega
  have hlt : i < ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length := by
    rw [hlen]; omega
  unfold rowLen
  rw [sortedParts_SW ha hw hle]
  simp only [SW]
  rw [List.getD_append _ _ _ _ hlt1, List.getD_append _ _ _ _ hlt,
    List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_range (by simpa using hlt)]

theorem rowLen_SW_p1 {a : ℕ} {w : List ℕ} (ha : 5 ≤ a)
    (hw : w.Pairwise (· > ·)) (hle : ∀ x ∈ w, x ≤ a - 2) {i : ℕ} (hi : i + 2 = a) :
    rowLen ((SW a w : List ℕ) : Multiset ℕ) i = a := by
  have hlen : ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length = a - 2 := by
    simp
  have hlen2 : (((List.range (a - 2)).map (fun k => 2 * a - 1 - k)) ++ [a, a]).length = a := by
    rw [List.length_append, hlen]; simp only [List.length_cons, List.length_nil]; omega
  have hlt1 : i < (((List.range (a - 2)).map (fun k => 2 * a - 1 - k)) ++ [a, a]).length := by
    rw [hlen2]; omega
  have hle' : ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length ≤ i := by
    rw [hlen]; omega
  have hidx : i - ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length = 0 := by
    rw [hlen]; omega
  unfold rowLen
  rw [sortedParts_SW ha hw hle]
  simp only [SW]
  rw [List.getD_append _ _ _ _ hlt1, List.getD_append_right _ _ _ _ hle', hidx]
  simp

theorem rowLen_SW_p2 {a : ℕ} {w : List ℕ} (ha : 5 ≤ a)
    (hw : w.Pairwise (· > ·)) (hle : ∀ x ∈ w, x ≤ a - 2) {i : ℕ} (hi : i + 1 = a) :
    rowLen ((SW a w : List ℕ) : Multiset ℕ) i = a := by
  have hlen : ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length = a - 2 := by
    simp
  have hlen2 : (((List.range (a - 2)).map (fun k => 2 * a - 1 - k)) ++ [a, a]).length = a := by
    rw [List.length_append, hlen]; simp only [List.length_cons, List.length_nil]; omega
  have hlt1 : i < (((List.range (a - 2)).map (fun k => 2 * a - 1 - k)) ++ [a, a]).length := by
    rw [hlen2]; omega
  have hle' : ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length ≤ i := by
    rw [hlen]; omega
  have hidx : i - ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length = 1 := by
    rw [hlen]; omega
  unfold rowLen
  rw [sortedParts_SW ha hw hle]
  simp only [SW]
  rw [List.getD_append _ _ _ _ hlt1, List.getD_append_right _ _ _ _ hle', hidx]
  simp

theorem rowLen_SW_short {a : ℕ} {w : List ℕ} (ha : 5 ≤ a)
    (hw : w.Pairwise (· > ·)) (hle : ∀ x ∈ w, x ≤ a - 2) {i : ℕ} (hi : a ≤ i) :
    rowLen ((SW a w : List ℕ) : Multiset ℕ) i = w.getD (i - a) 0 := by
  have hlen : ((List.range (a - 2)).map (fun k => 2 * a - 1 - k)).length = a - 2 := by
    simp
  have hlen2 : (((List.range (a - 2)).map (fun k => 2 * a - 1 - k)) ++ [a, a]).length = a := by
    rw [List.length_append, hlen]; simp only [List.length_cons, List.length_nil]; omega
  have hle' : (((List.range (a - 2)).map (fun k => 2 * a - 1 - k)) ++ [a, a]).length ≤ i := by
    rw [hlen2]; omega
  have hidx : i - (((List.range (a - 2)).map (fun k => 2 * a - 1 - k)) ++ [a, a]).length = i - a := by
    rw [hlen2]
  unfold rowLen
  rw [sortedParts_SW ha hw hle]
  simp only [SW]
  rw [List.getD_append_right _ _ _ _ hle', hidx]

/-- Every row index falls in one of the four described ranges. -/
theorem rowLen_cases {a i : ℕ} : i + 3 ≤ a ∨ i + 2 = a ∨ i + 1 = a ∨ a ≤ i := by
  omega

/-! ### 6. Row conditions -/

theorem row_big {a : ℕ} {w : List ℕ} (ha : 5 ≤ a)
    (hw : w.Pairwise (· > ·)) (hle : ∀ x ∈ w, x ≤ a - 2) {i : ℕ} (hi : i + 3 ≤ a) :
    (∀ j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i,
        T a w i j ∈ Finset.Icc 1 (rowLen ((SW a w : List ℕ) : Multiset ℕ) i)) ∧
      Set.InjOn (T a w i) (Set.Iio (rowLen ((SW a w : List ℕ) : Multiset ℕ) i)) := by
  rw [rowLen_SW_big ha hw hle hi]
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [T_big hi j, Finset.mem_Icc]
    omega
  · intro j hj j' hj' he
    rw [T_big hi j, T_big hi j'] at he
    simp only [Set.mem_Iio] at hj hj'
    omega

theorem row_p1 {a : ℕ} {w : List ℕ} (ha : 5 ≤ a)
    (hw : w.Pairwise (· > ·)) (hle : ∀ x ∈ w, x ≤ a - 2) {i : ℕ} (hi : i + 2 = a) :
    (∀ j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i,
        T a w i j ∈ Finset.Icc 1 (rowLen ((SW a w : List ℕ) : Multiset ℕ) i)) ∧
      Set.InjOn (T a w i) (Set.Iio (rowLen ((SW a w : List ℕ) : Multiset ℕ) i)) := by
  rw [rowLen_SW_p1 ha hw hle hi]
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [T_p1 hi j, Finset.mem_Icc]
    have := pi1_spec ha hj
    omega
  · intro j hj j' hj' he
    rw [T_p1 hi j, T_p1 hi j'] at he
    simp only [Set.mem_Iio] at hj hj'
    exact pi1_inj ha hj hj' he

theorem row_p2 {a : ℕ} {w : List ℕ} (ha : 5 ≤ a)
    (hw : w.Pairwise (· > ·)) (hle : ∀ x ∈ w, x ≤ a - 2) {i : ℕ} (hi : i + 1 = a) :
    (∀ j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i,
        T a w i j ∈ Finset.Icc 1 (rowLen ((SW a w : List ℕ) : Multiset ℕ) i)) ∧
      Set.InjOn (T a w i) (Set.Iio (rowLen ((SW a w : List ℕ) : Multiset ℕ) i)) := by
  rw [rowLen_SW_p2 ha hw hle hi]
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [T_p2 hi j, Finset.mem_Icc]
    have := pi2_spec ha hj
    omega
  · intro j hj j' hj' he
    rw [T_p2 hi j, T_p2 hi j'] at he
    simp only [Set.mem_Iio] at hj hj'
    exact pi2_inj ha hj hj' he

theorem row_short {a : ℕ} {w : List ℕ} (ha : 5 ≤ a)
    (hw : w.Pairwise (· > ·)) (hle : ∀ x ∈ w, x ≤ a - 2) {i : ℕ} (hi : a ≤ i) :
    (∀ j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i,
        T a w i j ∈ Finset.Icc 1 (rowLen ((SW a w : List ℕ) : Multiset ℕ) i)) ∧
      Set.InjOn (T a w i) (Set.Iio (rowLen ((SW a w : List ℕ) : Multiset ℕ) i)) := by
  rw [rowLen_SW_short ha hw hle hi]
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [T_short ha hi j, Finset.mem_Icc]
    omega
  · intro j hj j' hj' he
    rw [T_short ha hi j, T_short ha hi j'] at he
    simp only [Set.mem_Iio] at hj hj'
    omega

/-! ### 7. Column conditions

At column `j` the entries are: tail rows `L - j` with `L >= a+2` (so `>= a+2-j`), the two equal
rows `pi1`, `pi2` with entries `<= a+1-j` and explicitly distinct from one another, and the short
rows `v - j` with `v <= a-2` (so `v - j < a+2-j`), where the short values `v` are exactly the
strictly decreasing entries of `w`. -/

theorem col_big_big {a : ℕ} {w : List ℕ} (ha : 5 ≤ a)
    (hw : w.Pairwise (· > ·)) (hle : ∀ x ∈ w, x ≤ a - 2) {i i' j : ℕ}
    (hi : i + 3 ≤ a) (hi' : i' + 3 ≤ a) (hne : i ≠ i')
    (hj : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i') :
    T a w i j ≠ T a w i' j := by
  rw [rowLen_SW_big ha hw hle hi] at hj
  rw [rowLen_SW_big ha hw hle hi'] at hj'
  rw [T_big hi j, T_big hi' j]
  omega

theorem col_big_p1 {a : ℕ} {w : List ℕ} (ha : 5 ≤ a)
    (hw : w.Pairwise (· > ·)) (hle : ∀ x ∈ w, x ≤ a - 2) {i i' j : ℕ}
    (hi : i + 3 ≤ a) (hi' : i' + 2 = a)
    (hj : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i') :
    T a w i j ≠ T a w i' j := by
  rw [T_big hi j, T_p1 hi' j]
  rw [rowLen_SW_big ha hw hle hi] at hj
  rw [rowLen_SW_p1 ha hw hle hi'] at hj'
  have := pi1_spec ha hj'
  omega

theorem col_big_p2 {a : ℕ} {w : List ℕ} (ha : 5 ≤ a)
    (hw : w.Pairwise (· > ·)) (hle : ∀ x ∈ w, x ≤ a - 2) {i i' j : ℕ}
    (hi : i + 3 ≤ a) (hi' : i' + 1 = a)
    (hj : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i') :
    T a w i j ≠ T a w i' j := by
  rw [T_big hi j, T_p2 hi' j]
  rw [rowLen_SW_big ha hw hle hi] at hj
  rw [rowLen_SW_p2 ha hw hle hi'] at hj'
  have := pi2_spec ha hj'
  omega

theorem col_big_short {a : ℕ} {w : List ℕ} (ha : 5 ≤ a)
    (hw : w.Pairwise (· > ·)) (hle : ∀ x ∈ w, x ≤ a - 2) {i i' j : ℕ}
    (hi : i + 3 ≤ a) (hi' : a ≤ i')
    (hj : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i') :
    T a w i j ≠ T a w i' j := by
  rw [T_big hi j, T_short ha hi' j]
  rw [rowLen_SW_big ha hw hle hi] at hj
  rw [rowLen_SW_short ha hw hle hi'] at hj'
  have hmem : w.getD (i' - a) 0 ∈ w := getD_mem (by omega)
  have hvle := hle _ hmem
  omega

theorem col_p1_p1 {a : ℕ} {w : List ℕ} (_ha : 5 ≤ a)
    (_hw : w.Pairwise (· > ·)) (_hle : ∀ x ∈ w, x ≤ a - 2) {i i' j : ℕ}
    (hi : i + 2 = a) (hi' : i' + 2 = a) (hne : i ≠ i')
    (_hj : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i)
    (_hj' : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i') :
    T a w i j ≠ T a w i' j := by
  rw [T_p1 hi j, T_p1 hi' j]
  exact absurd (by omega : i = i') hne

theorem col_p2_p2 {a : ℕ} {w : List ℕ} (_ha : 5 ≤ a)
    (_hw : w.Pairwise (· > ·)) (_hle : ∀ x ∈ w, x ≤ a - 2) {i i' j : ℕ}
    (hi : i + 1 = a) (hi' : i' + 1 = a) (hne : i ≠ i')
    (_hj : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i)
    (_hj' : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i') :
    T a w i j ≠ T a w i' j := by
  rw [T_p2 hi j, T_p2 hi' j]
  exact absurd (by omega : i = i') hne

theorem col_p1_p2 {a : ℕ} {w : List ℕ} (ha : 5 ≤ a)
    (hw : w.Pairwise (· > ·)) (hle : ∀ x ∈ w, x ≤ a - 2) {i i' j : ℕ}
    (hi : i + 2 = a) (hi' : i' + 1 = a)
    (hj : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i') :
    T a w i j ≠ T a w i' j := by
  rw [T_p1 hi j, T_p2 hi' j]
  rw [rowLen_SW_p1 ha hw hle hi] at hj
  rw [rowLen_SW_p2 ha hw hle hi'] at hj'
  exact pi_ne ha hj

theorem col_p1_short {a : ℕ} {w : List ℕ} (ha : 5 ≤ a)
    (hw : w.Pairwise (· > ·)) (hle : ∀ x ∈ w, x ≤ a - 2) (hno2 : 2 ∉ w) {i i' j : ℕ}
    (hi : i + 2 = a) (hi' : a ≤ i')
    (hj : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i') :
    T a w i j ≠ T a w i' j := by
  rw [T_p1 hi j, T_short ha hi' j]
  rw [rowLen_SW_p1 ha hw hle hi] at hj
  rw [rowLen_SW_short ha hw hle hi'] at hj'
  have hmem : w.getD (i' - a) 0 ∈ w := getD_mem (by omega)
  have hvle := hle _ hmem
  have hv2 : w.getD (i' - a) 0 ≠ 2 := fun h => hno2 (h ▸ hmem)
  simp only [pi1]
  split_ifs <;> omega

theorem col_p2_short {a : ℕ} {w : List ℕ} (ha : 5 ≤ a)
    (hw : w.Pairwise (· > ·)) (hle : ∀ x ∈ w, x ≤ a - 2) {i i' j : ℕ}
    (hi : i + 1 = a) (hi' : a ≤ i')
    (hj : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i') :
    T a w i j ≠ T a w i' j := by
  rw [T_p2 hi j, T_short ha hi' j]
  rw [rowLen_SW_p2 ha hw hle hi] at hj
  rw [rowLen_SW_short ha hw hle hi'] at hj'
  have hmem : w.getD (i' - a) 0 ∈ w := getD_mem (by omega)
  have hvle := hle _ hmem
  simp only [pi2]
  split_ifs <;> omega

theorem col_short_short {a : ℕ} {w : List ℕ} (ha : 5 ≤ a)
    (hw : w.Pairwise (· > ·)) (hle : ∀ x ∈ w, x ≤ a - 2) {i i' j : ℕ}
    (hi : a ≤ i) (hi' : a ≤ i') (hne : i ≠ i')
    (hj : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i)
    (hj' : j < rowLen ((SW a w : List ℕ) : Multiset ℕ) i') :
    T a w i j ≠ T a w i' j := by
  rw [rowLen_SW_short ha hw hle hi] at hj
  rw [rowLen_SW_short ha hw hle hi'] at hj'
  rw [T_short ha hi j, T_short ha hi' j]
  intro heq
  have hv : w.getD (i - a) 0 = w.getD (i' - a) 0 := by omega
  have hki : i - a < w.length := getD_ne_zero_lt (by omega)
  have hki' : i' - a < w.length := getD_ne_zero_lt (by omega)
  have hv' : w[i - a] = w[i' - a] := by
    rw [← List.getD_eq_getElem w 0 hki, ← List.getD_eq_getElem w 0 hki']
    exact hv
  have hidx : i - a = i' - a := getElem_inj_of_gt hw hki hki' hv'
  omega

/-! ### 8. The theorem -/

/-- `SW a w` is Latin for every `a >= 5` and every strictly decreasing `w` containing `1`, not
containing `2`, with all entries at most `a-2`. -/
theorem latin_SW (a : ℕ) (w : List ℕ) (ha : 5 ≤ a)
    (hw : w.Pairwise (· > ·)) (_h1 : 1 ∈ w) (hno2 : 2 ∉ w)
    (hle : ∀ x ∈ w, x ≤ a - 2) :
    IsLatin ((SW a w : List ℕ) : Multiset ℕ) := by
  classical
  refine ⟨T a w, ?_, ?_⟩
  · intro i
    rcases rowLen_cases (a := a) (i := i) with h1 | h2 | h3 | h4
    · exact row_big ha hw hle h1
    · exact row_p1 ha hw hle h2
    · exact row_p2 ha hw hle h3
    · exact row_short ha hw hle h4
  · intro i i' j hne hj hj'
    rcases rowLen_cases (a := a) (i := i) with h1 | h2 | h3 | h4 <;>
      rcases rowLen_cases (a := a) (i := i') with h1' | h2' | h3' | h4'
    · exact col_big_big ha hw hle h1 h1' hne hj hj'
    · exact col_big_p1 ha hw hle h1 h2' hj hj'
    · exact col_big_p2 ha hw hle h1 h3' hj hj'
    · exact col_big_short ha hw hle h1 h4' hj hj'
    · exact fun he => col_big_p1 ha hw hle h1' h2 hj' hj he.symm
    · exact col_p1_p1 ha hw hle h2 h2' hne hj hj'
    · exact col_p1_p2 ha hw hle h2 h3' hj hj'
    · exact col_p1_short ha hw hle hno2 h2 h4' hj hj'
    · exact fun he => col_big_p2 ha hw hle h1' h3 hj' hj he.symm
    · exact fun he => col_p1_p2 ha hw hle h2' h3 hj' hj he.symm
    · exact col_p2_p2 ha hw hle h3 h3' hne hj hj'
    · exact col_p2_short ha hw hle h3 h4' hj hj'
    · exact fun he => col_big_short ha hw hle h1' h4 hj' hj he.symm
    · exact fun he => col_p1_short ha hw hle hno2 h2' h4 hj' hj he.symm
    · exact fun he => col_p2_short ha hw hle h3' h4 hj' hj he.symm
    · exact col_short_short ha hw hle h4 h4' hne hj hj'

/-! ### 9. The two residuals and the assembly of the step -/

/-- `R2.H2` with the proved family removed, in the case that the doubled part is the maximum. -/
def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ),
    lam.parts.count a = 2 → (∀ b ≠ a, lam.parts.count b ≤ 1) →
    (∃ b ∈ lam.parts, b < a) →
    IsWide lam.parts →
    (∀ p ∈ lam.parts, p ≤ a) →
    ¬ (∃ (a : ℕ) (w : List ℕ), 5 ≤ a ∧ w.Pairwise (· > ·) ∧ 1 ∈ w ∧ 2 ∉ w ∧
        (∀ x ∈ w, x ≤ a - 2) ∧ lam.parts = ((SW a w : List ℕ) : Multiset ℕ)) →
    IsLatin lam.parts

/-- `R2.H2` with the proved family removed, in the case that some part exceeds the doubled
part. -/
def H2 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ),
    lam.parts.count a = 2 → (∀ b ≠ a, lam.parts.count b ≤ 1) →
    (∃ b ∈ lam.parts, b < a) →
    IsWide lam.parts →
    (∃ c ∈ lam.parts, a < c) →
    ¬ (∃ (a : ℕ) (w : List ℕ), 5 ≤ a ∧ w.Pairwise (· > ·) ∧ 1 ∈ w ∧ 2 ∉ w ∧
        (∀ x ∈ w, x ≤ a - 2) ∧ lam.parts = ((SW a w : List ℕ) : Multiset ℕ)) →
    IsLatin lam.parts

/-- The step `opg-wide-partition-conjecture.R2.H2` follows from its two residuals, the family
`SW a w` (`a >= 5`) being proved Latin in this file. -/
theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2.H2 := by
  intro h1 h2 n lam a hcount huniq hsmall hwide
  by_cases hfam : ∃ (a' : ℕ) (w : List ℕ), 5 ≤ a' ∧ w.Pairwise (· > ·) ∧ 1 ∈ w ∧
      2 ∉ w ∧ (∀ x ∈ w, x ≤ a' - 2) ∧
      lam.parts = ((SW a' w : List ℕ) : Multiset ℕ)
  · obtain ⟨a', w, ha', hw', h1', hno2', hle', heq⟩ := hfam
    rw [heq]
    exact latin_SW a' w ha' hw' h1' hno2' hle'
  · by_cases hmax : ∀ p ∈ lam.parts, p ≤ a
    · exact h1 n lam a hcount huniq hsmall hwide hmax hfam
    · push_neg at hmax
      exact h2 n lam a hcount huniq hsmall hwide hmax hfam

end OMA.R_opg_wide_partition_conjecture_R2_H2_R13
