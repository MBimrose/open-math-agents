-- Credit: @MBimrose
import OMAReductions.R_opg_wide_partition_conjecture_R2

-- Reduction opg-wide-partition-conjecture.R2.H2.R3 of step opg-wide-partition-conjecture.R2.H2

/-!
# Refinement of the step `opg-wide-partition-conjecture.R2.H2`: the shape `(a, a, b)` is proved

The step `R2.H2` (`h2_nonminimal_repeated`, merged in `reductions/opg-wide-partition-conjecture.R2.lean`)
says: a wide partition with a part `a` occurring exactly twice, every other part occurring at most
once, and some part below `a`, is Latin.

This file proves the **whole two-value case** of that step outright. If the partition has no third
distinct part value, it is `a ::ₘ a ::ₘ {b}` with `b < a`; wideness gives `card = 3 ≤ sup = a`, so
`3 ≤ a`, and the explicit tableau

* row `0` = the cyclic shift by `2` of `1, …, a`,
* row `1` = the cyclic shift by `1` of `1, …, a`,
* row `2` = the identity `j ↦ j + 1` (only the first `b` columns are used)

is a Latin tableau (`latin_aab`, proved below, for all `3 ≤ a`, `1 ≤ b ≤ a`). This covers every
`(a, a, b)` uniformly, in particular `b = 1, 2` and `b = a`.

The two residuals are strict weakenings of `R2.H2`, obtained by removing the proved family:

* `H1`: at least three distinct part values, and the doubled part is the maximum;
* `H2`: at least three distinct part values, and some part exceeds the doubled part.

`theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2.H2` assembles the step from the
two residuals plus the proved family. Every shape with three or more distinct part values stays in
the residuals, e.g. `(5,5,3,2,1)`, `(6,6,5,4)`, `(7,7,6,5,4,3,2,1)`.

Every lemma used here is proved in this file; nothing is taken from another development. The
dominance bound `card ≤ sup` (`card_le_sup_of_isWide` below) and the `conjugate`/`sortedParts`
bookkeeping follow the pattern of the merged reduction
`reductions/opg-wide-partition-conjecture.R2.H1.R1.lean` (@MBimrose): prove one infinite family
inside the file and leave the rest as residuals. The `(a, a, b)` tableau is built here from
scratch — the three rows are cyclic shifts of `1, …, a` by `2`, `1` and `0` — and the column
condition is discharged by elementary modular arithmetic (a shift by `c` with `0 < c < a` never
fixes a column, and two shifts differing by `1` or `2` differ in every used column, using `b ≤ a`).

A sibling reduction of the same step, `R2.H2.R2` (pull request #272452), removes a different and
disjoint infinite family (doubled **maximum** with no part `a - 2`). The two files are independent:
`R2.H2.R2` keeps every two-value shape `(a, a, b)` with `b ≠ a - 2` in its residual, and this file
removes all of them, so the residuals here are strictly narrower on that side.
-/

namespace OMA.R_opg_wide_partition_conjecture_R2_H2_R3

open OMA.S_opg_wide_partition_conjecture

/-! ### Plumbing: `|m| ≤ max m` for a wide multiset of positive integers -/

/-- Sorting a weakly decreasing list gives the list back. -/
theorem sortedParts_coe_eq {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    sortedParts (↑l : Multiset ℕ) = l := by
  rw [sortedParts, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ h

/-- The maximum of a nonempty multiset is one of its elements. -/
theorem sup_mem_of_ne_zero {m : Multiset ℕ} (hm : m ≠ 0) : m.sup ∈ m := by
  induction m using Multiset.induction_on with
  | empty => exact absurd rfl hm
  | cons a s ih =>
    rw [Multiset.sup_cons]
    by_cases hs : s = 0
    · subst hs
      simp
    · have hmem : s.sup ∈ s := ih hs
      rcases le_total a s.sup with hle | hle
      · rw [sup_eq_right.mpr hle]
        exact Multiset.mem_cons_of_mem hmem
      · rw [sup_eq_left.mpr hle]
        exact Multiset.mem_cons_self a s

/-- The first entry of the conjugate list of a multiset of positive integers is its cardinality. -/
theorem conjugate_take_one_sum {m : Multiset ℕ} (hpos : ∀ p ∈ m, 0 < p) :
    ((conjugate m).take 1).sum = m.card := by
  rcases eq_or_ne m 0 with hm | hm
  · subst hm
    simp [conjugate]
  · have hsup : 0 < m.sup := hpos m.sup (sup_mem_of_ne_zero hm)
    obtain ⟨n, hn⟩ : ∃ n, m.sup = n + 1 := ⟨m.sup - 1, by omega⟩
    have h0 : (List.range (n + 1)).take 1 = [0] := by simp
    have hc : (conjugate m).take 1 = [m.countP (fun p => 0 < p)] := by
      simp only [conjugate, hn]
      rw [← List.map_take, h0]
      simp
    rw [hc, List.sum_singleton]
    exact Multiset.countP_eq_card.mpr hpos

/-- The first entry of the descending sort of a multiset is its maximum. -/
theorem sortedParts_take_one_sum {m : Multiset ℕ} (hm : m ≠ 0) :
    ((sortedParts m).take 1).sum = m.sup := by
  have hmem : m.sup ∈ m := sup_mem_of_ne_zero hm
  have hle : ∀ b ∈ m.erase m.sup, b ≤ m.sup := fun b hb =>
    Multiset.le_sup (Multiset.mem_of_mem_erase hb)
  have hcons : m = m.sup ::ₘ m.erase m.sup := (Multiset.cons_erase hmem).symm
  have hs : sortedParts m = m.sup :: sortedParts (m.erase m.sup) := by
    simp only [sortedParts]
    have hstep : (m.sup ::ₘ m.erase m.sup).sort (· ≥ ·) =
        m.sup :: (m.erase m.sup).sort (· ≥ ·) :=
      Multiset.sort_cons (a := m.sup) (s := m.erase m.sup) (r := (· ≥ ·))
        (fun b hb => hle b hb)
    conv_lhs => rw [hcons]
    exact hstep
  rw [hs]
  simp

/-- For a wide multiset of positive integers the number of parts is at most the largest part
(submultiset `mu = m` in the dominance definition, at prefix length `k = 1`). -/
theorem card_le_sup_of_isWide (m : Multiset ℕ) (hpos : ∀ p ∈ m, 0 < p) (hw : IsWide m) :
    m.card ≤ m.sup := by
  rcases eq_or_ne m 0 with hm | hm
  · subst hm
    simp
  · have hd := hw m (le_refl m) 1
    have h1 : ((conjugate m).take 1).sum = m.card := conjugate_take_one_sum (m := m) hpos
    have h2 : ((sortedParts m).take 1).sum = m.sup := sortedParts_take_one_sum (m := m) hm
    rw [h1, h2] at hd
    exact hd

/-! ### The family `(a, a, b)` is Latin -/

/-- **The family `(a, a, b)` is Latin**: for `3 ≤ a` and `1 ≤ b ≤ a` the multiset `{a, a, b}`
has a Latin tableau.  The rows are the cyclic shifts by `2`, `1`, `0`. -/
theorem latin_aab {a b : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hba : b ≤ a) :
    IsLatin (Multiset.replicate 2 a + ({b} : Multiset ℕ)) := by
  set S : Multiset ℕ := Multiset.replicate 2 a + ({b} : Multiset ℕ) with hS
  have hSc : S = (([a, a, b] : List ℕ) : Multiset ℕ) := by
    rw [hS, ← Multiset.cons_coe (a := a) (l := [a, b]),
      ← Multiset.cons_coe (a := a) (l := [b]),
      ← Multiset.cons_coe (a := b) (l := [])]
    simp [Multiset.replicate_succ, Multiset.cons_add]
  have hsort : sortedParts S = [a, a, b] := by
    have h1 : ((sortedParts S : List ℕ) : Multiset ℕ) = S := by
      simp [sortedParts, Multiset.sort_eq]
    have hperm : (sortedParts S).Perm [a, a, b] :=
      Multiset.coe_eq_coe.mp (by rw [h1]; exact hSc)
    have hp : (sortedParts S).Pairwise (· ≥ ·) := by simp [sortedParts]
    have hq : ([a, a, b] : List ℕ).Pairwise (· ≥ ·) := by
      simp
      omega
    exact hperm.eq_of_pairwise' hp hq
  have rowLen_shape : rowLen S 0 = a ∧ rowLen S 1 = a ∧ rowLen S 2 = b := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [rowLen, hsort] <;> rfl
  have rowLen_shape_zero : ∀ i, 3 ≤ i → rowLen S i = 0 := by
    intro i hi
    rw [rowLen, hsort]
    exact List.getD_eq_default _ _ (by simp; omega)
  have rowLen_pos_lt_three : ∀ i, 0 < rowLen S i → i < 3 := by
    intro i h
    by_contra hcon
    rw [not_lt] at hcon
    rw [rowLen_shape_zero i hcon] at h
    exact absurd h (by omega)
  -- the tableau: row 0 is the shift by 2, row 1 the shift by 1, row 2 the identity
  set T : ℕ → ℕ → ℕ := fun i j =>
    if i = 0 then (if j + 2 < a then j + 3 else j + 3 - a)
    else if i = 1 then (if j + 1 < a then j + 2 else j + 2 - a) else j + 1 with hT
  have T_zero : ∀ j, T 0 j = if j + 2 < a then j + 3 else j + 3 - a := by
    intro j
    simp [T]
  have T_one : ∀ j, T 1 j = if j + 1 < a then j + 2 else j + 2 - a := by
    intro j
    simp [T]
  have T_two : ∀ i j, T (i + 2) j = j + 1 := by
    intro i j
    have h0 : ¬ (i + 2 = 0) := by omega
    have h1 : ¬ (i + 2 = 1) := by omega
    simp only [T, h0, h1, if_true, if_false]
  have T_two' : ∀ j, T 2 j = j + 1 := fun j => T_two 0 j
  have T_mem_row0 : ∀ j, j < a → T 0 j ∈ Finset.Icc 1 a := by
    intro j hj
    rw [T_zero]
    split_ifs with h
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [not_lt] at h
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have T_mem_row1 : ∀ j, j < a → T 1 j ∈ Finset.Icc 1 a := by
    intro j hj
    rw [T_one]
    split_ifs with h
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [not_lt] at h
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have T_mem_row2 : ∀ j, j < b → T 2 j ∈ Finset.Icc 1 b := by
    intro j hj
    rw [T_two']
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have T_mem : ∀ i j, j < rowLen S i → T i j ∈ Finset.Icc 1 (rowLen S i) := by
    intro i j hj
    obtain ⟨h0, h1, h2⟩ := rowLen_shape
    rcases i with _ | _ | _ | k
    · rw [h0] at hj ⊢
      exact T_mem_row0 j hj
    · rw [h1] at hj ⊢
      exact T_mem_row1 j hj
    · rw [h2] at hj ⊢
      exact T_mem_row2 j hj
    · rw [rowLen_shape_zero (k + 3) (by omega)] at hj
      omega
  have T_inj_row0 : Set.InjOn (T 0) (Set.Iio a) := by
    intro j hj j' hj' heq
    simp only [Set.mem_Iio] at hj hj' heq
    rw [T_zero, T_zero] at heq
    split_ifs at heq <;> omega
  have T_inj_row1 : Set.InjOn (T 1) (Set.Iio a) := by
    intro j hj j' hj' heq
    simp only [Set.mem_Iio] at hj hj' heq
    rw [T_one, T_one] at heq
    split_ifs at heq <;> omega
  have T_inj_row2 : Set.InjOn (T 2) (Set.Iio b) := by
    intro j _ j' _ heq
    rw [T_two', T_two'] at heq
    omega
  have T_inj : ∀ i, Set.InjOn (T i) (Set.Iio (rowLen S i)) := by
    intro i
    obtain ⟨h0, h1, h2⟩ := rowLen_shape
    rcases i with _ | _ | _ | k
    · rw [h0]
      exact T_inj_row0
    · rw [h1]
      exact T_inj_row1
    · rw [h2]
      exact T_inj_row2
    · rw [rowLen_shape_zero (k + 3) (by omega)]
      simp
  have T_col_01 : ∀ j, j < a → j < a → T 0 j ≠ T 1 j := by
    intro j h hj
    rw [T_zero, T_one]
    split_ifs <;> omega
  have T_col_02 : ∀ j, j < a → j < b → T 0 j ≠ T 2 j := by
    intro j h hj
    rw [T_zero, T_two']
    split_ifs <;> omega
  have T_col_12 : ∀ j, j < a → j < b → T 1 j ≠ T 2 j := by
    intro j h hj
    rw [T_one, T_two']
    split_ifs <;> omega
  have T_col : ∀ i i' j, i ≠ i' → j < rowLen S i → j < rowLen S i' → T i j ≠ T i' j := by
    intro i i' j hne hj hj'
    obtain ⟨h0, h1, h2⟩ := rowLen_shape
    rcases i with _ | _ | _ | k
    · rcases i' with _ | _ | _ | k'
      · exact absurd rfl hne
      · rw [h0] at hj; rw [h1] at hj'
        exact T_col_01 j hj hj'
      · rw [h0] at hj; rw [h2] at hj'
        exact T_col_02 j hj hj'
      · rw [rowLen_shape_zero (k' + 3) (by omega)] at hj'
        omega
    · rcases i' with _ | _ | _ | k'
      · rw [h1] at hj; rw [h0] at hj'
        exact Ne.symm (T_col_01 j hj' hj)
      · exact absurd rfl hne
      · rw [h1] at hj; rw [h2] at hj'
        exact T_col_12 j hj hj'
      · rw [rowLen_shape_zero (k' + 3) (by omega)] at hj'
        omega
    · rcases i' with _ | _ | _ | k'
      · rw [h2] at hj; rw [h0] at hj'
        exact Ne.symm (T_col_02 j hj' hj)
      · rw [h2] at hj; rw [h1] at hj'
        exact Ne.symm (T_col_12 j hj' hj)
      · exact absurd rfl hne
      · rw [rowLen_shape_zero (k' + 3) (by omega)] at hj'
        omega
    · rw [rowLen_shape_zero (k + 3) (by omega)] at hj
      omega
  exact ⟨T, fun i => ⟨fun j hj => T_mem i j hj, T_inj i⟩, fun i i' j hne hj hj' =>
    T_col i i' j hne hj hj'⟩

/-! ### The two residuals (strict weakenings of `R2.H2`) -/

/-- `R2.H2` with the two-value family removed, in the case that the doubled part is the maximum. -/
def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ),
    lam.parts.count a = 2 → (∀ b ≠ a, lam.parts.count b ≤ 1) →
    (∃ b ∈ lam.parts, b < a) →
    (∃ c ∈ lam.parts, c ≠ a ∧ ∃ d ∈ lam.parts, d ≠ a ∧ d ≠ c) →
    (∀ p ∈ lam.parts, p ≤ a) →
    IsWide lam.parts → IsLatin lam.parts

/-- `R2.H2` with the two-value family removed, in the case that some part exceeds the doubled part. -/
def H2 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ),
    lam.parts.count a = 2 → (∀ b ≠ a, lam.parts.count b ≤ 1) →
    (∃ b ∈ lam.parts, b < a) →
    (∃ c ∈ lam.parts, c ≠ a ∧ ∃ d ∈ lam.parts, d ≠ a ∧ d ≠ c) →
    (∃ c ∈ lam.parts, a < c) →
    IsWide lam.parts → IsLatin lam.parts

/-- The two-value case of `R2.H2`: `lam.parts = a ::ₘ a ::ₘ {b}` with `b < a` is Latin. -/
theorem two_value_case {n : ℕ} (lam : Nat.Partition n) (a b : ℕ)
    (hcount : lam.parts.count a = 2) (huniq : ∀ c ≠ a, lam.parts.count c ≤ 1)
    (hbmem : b ∈ lam.parts) (hblt : b < a)
    (hthree : ∀ c ∈ lam.parts, c ≠ a → ∀ d ∈ lam.parts, d ≠ a → d = c)
    (hw : IsWide lam.parts) : IsLatin lam.parts := by
  have hbne : b ≠ a := by omega
  have hsub : ∀ x ∈ lam.parts, x = a ∨ x = b := by
    intro x hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · exact Or.inr (hthree x hx hxa b hbmem hbne).symm
  have hcountb : lam.parts.count b = 1 := by
    have hge : 1 ≤ lam.parts.count b := Multiset.one_le_count_iff_mem.mpr hbmem
    have hle : lam.parts.count b ≤ 1 := huniq b hbne
    omega
  have hshape : lam.parts = Multiset.replicate 2 a + ({b} : Multiset ℕ) := by
    refine Multiset.count_injective ?_
    funext x
    simp only [Multiset.count_add, Multiset.count_replicate, Multiset.count_singleton]
    by_cases hxa : x = a
    · rw [hxa, if_pos rfl, if_neg (by omega : ¬ a = b), hcount]
    · rw [if_neg (by omega : ¬ a = x)]
      by_cases hxb : x = b
      · rw [hxb, if_pos rfl, Nat.zero_add, hcountb]
      · rw [if_neg (by omega : ¬ x = b), Nat.zero_add]
        have hnotmem : x ∉ lam.parts := by
          intro hx
          rcases hsub x hx with h | h
          · exact hxa h
          · exact hxb h
        rw [Multiset.count_eq_zero.mpr hnotmem]
  have hcard : lam.parts.card ≤ lam.parts.sup :=
    card_le_sup_of_isWide lam.parts (fun p hp => lam.parts_pos hp) hw
  have hcardS : (Multiset.replicate 2 a + ({b} : Multiset ℕ)).card = 3 := by
    rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton]
  have hsupS : (Multiset.replicate 2 a + ({b} : Multiset ℕ)).sup = a := by
    refine le_antisymm (Multiset.sup_le.mpr ?_) (Multiset.le_sup (s := Multiset.replicate 2 a + ({b} : Multiset ℕ)) (by simp))
    intro x hx
    simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at hx
    omega
  have ha : 3 ≤ a := by
    rw [hshape, hcardS, hsupS] at hcard
    omega
  have hb1 : 1 ≤ b := by
    have := lam.parts_pos hbmem
    omega
  have := latin_aab ha hb1 (by omega : b ≤ a)
  rwa [hshape]

theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2.H2 := by
  intro h1 h2 n lam a hcount huniq hsmall hw
  by_cases hthree : ∃ c ∈ lam.parts, c ≠ a ∧ ∃ d ∈ lam.parts, d ≠ a ∧ d ≠ c
  · by_cases hmax : ∀ p ∈ lam.parts, p ≤ a
    · exact h1 n lam a hcount huniq hsmall hthree hmax hw
    · push_neg at hmax
      exact h2 n lam a hcount huniq hsmall hthree hmax hw
  · push_neg at hthree
    obtain ⟨b, hbmem, hblt⟩ := hsmall
    exact two_value_case lam a b hcount huniq hbmem hblt hthree hw

end OMA.R_opg_wide_partition_conjecture_R2_H2_R3
