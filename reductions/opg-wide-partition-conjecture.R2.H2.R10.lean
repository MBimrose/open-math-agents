-- Credit: @MBimrose
import OMAReductions.R_opg_wide_partition_conjecture_R2

-- Reduction opg-wide-partition-conjecture.R2.H2.R10 of step opg-wide-partition-conjecture.R2.H2

/-!
# Two infinite cyclic-shift families of Latin wide partitions

Step `R2.H2` says: a wide partition whose repeated part `a` occurs exactly twice, every other part
at most once, and with some part below `a`, is Latin.

This file proves two **unconditional infinite families** of shapes by writing down explicit
tableaux, and then states the residual exactly.  Wideness is never used below, so both results hold
for the shapes alone.

## The construction

Every row is a **cyclic shift** of `1, …, L` for its own length `L`:
`T i j = (j + sᵢ) mod Lᵢ + 1`.  Such a row is automatically a permutation of `1, …, Lᵢ`
(`cyc_mem`, `cyc_injOn`), so the Latin condition collapses to a *pairwise* condition on the shift
vector `(sᵢ)`: for all `i < i'` and all `j < L_{i'}`

  `(j + sᵢ) mod Lᵢ ≠ (j + s_{i'}) mod L_{i'}`.

`cyclic_collision_iff` characterises the failure exactly.  If `B ≤ A` (so `A` is the longer row),
`0 < B`, `s < A`, `t < B`, then

  `(∃ j < B, cyc A s j = cyc B t j) ↔ (s = t ∨ (s = t + (A - B) ∧ 0 < t))`.

So a collision occurs exactly when the two shifts agree, or when the *shorter* row is shifted up by
precisely the length difference `A - B`.  Two consequences are used below:

* `cyclic_safe_lt`: `s < t` is always column safe — the longer row has the smaller shift;
* `cyclic_safe_of_no_gap`: any pair of shifts failing the displayed criterion is column safe.

## Family 1 — the staircase condition `λᵢ ≥ i + 1`

Row `i` is given shift `i` (`latin_of_staircase`).  Then `i < λᵢ` (admissibility) and, for
`i < i'`, the longer row `i` carries the smaller shift `i < i'`, so the pair is safe by
`cyclic_safe_lt`.  Because row lengths are sorted decreasingly, `λᵢ ≥ i + 1` for all `i` is exactly
the statement that the partition contains the staircase `(card, card-1, …, 1)`.  Hence
**every partition whose smallest part is at least its number of parts is Latin**
(`latin_of_min_ge_card`) — an infinite family with no restriction on size or number of rows.

## Family 2 — the decreasing shifts `sᵢ = card - 1 - i`

`latin_of_down_shifts`: if `card ≤ λᵢ + i` for every `i < card` (admissibility) and no row drop
equals the index gap, `λᵢ - λ_{i'} ≠ i' - i` for `i < i' < card - 1` (safety), the shape is Latin.
Here longer rows carry larger shifts, which is precisely the direction the collision criterion
allows, and the diagonal condition forbids the one bad configuration `s = t + (A - B)`.  This family
does contain shapes of *minimum part smaller than the number of rows*, which Family 1 misses:
all partitions with two rows are covered, as are `(4,2,1)`, `(3,3,1)`, `(5,2,1)`, `(3,3,2)`,
`(5,3,2)`, …  Family 1 alone does not reach them.

## What is assumed and what remains

Both families are proved here with no hypothesis.  The two residuals `H1`, `H2` of step `R2.H2`
are the shapes that satisfy **neither** family's conditions, split by the number of rows
(`5 ≤ card`, resp. `card ≤ 4`).  Each residual is a strict weakening of `R2.H2`: a proof of `H1`
or `H2` still has to produce a Latin tableau for its shapes, but it may presuppose the two
families proved here.
-/

namespace OMA.R_opg_wide_partition_conjecture_R2_H2_R10

open OMA.S_opg_wide_partition_conjecture

/-! ## 1. Cyclic rows and the collision criterion -/

private def cyc (L s j : ℕ) : ℕ := (j + s) % L + 1

theorem cyc_mem {L s j : ℕ} (hL : 0 < L) : cyc L s j ∈ Finset.Icc 1 L := by
  have h : (j + s) % L < L := Nat.mod_lt _ hL
  simp only [cyc, Finset.mem_Icc]
  omega

theorem cyc_injOn {L s : ℕ} (_ : 0 < L) : Set.InjOn (cyc L s) (Set.Iio L) := by
  intro j hj j' hj' h
  simp only [Set.mem_Iio] at hj hj'
  simp only [cyc] at h
  have hmod : (j + s) % L = (j' + s) % L := by omega
  have h2 : j ≡ j' [MOD L] := Nat.ModEq.add_right_cancel' s hmod
  exact h2.eq_of_lt_of_lt hj hj'

/-- **The collision criterion.**  For a longer row `A` (shift `s`) and a shorter row `B ≤ A`
(shift `t`), the two cyclic rows meet in a column below `B` exactly when the shifts agree, or when
the shorter row is shifted up by the length difference `A - B`. -/
theorem cyclic_collision_iff {A B s t : ℕ} (hBA : B ≤ A) (hB : 0 < B) (hs : s < A) (ht : t < B) :
    (∃ j, j < B ∧ cyc A s j = cyc B t j) ↔ (s = t ∨ (s = t + (A - B) ∧ 0 < t)) := by
  have hA : 0 < A := lt_of_lt_of_le hB hBA
  constructor
  · rintro ⟨j, hj, heq⟩
    set k := (j + s) / A with hk
    set l := (j + t) / B with hl
    set x := (j + s) % A with hx
    have hxs : x = (j + t) % B := by
      simp only [cyc] at heq
      omega
    have h1 : j + s = k * A + x := by
      have := Nat.div_add_mod (j + s) A
      simp only [hk, hx, Nat.mul_comm]
      omega
    have h2 : j + t = l * B + x := by
      have := Nat.div_add_mod (j + t) B
      simp only [hl, hxs, Nat.mul_comm]
      omega
    have hxlt : x < B := by
      rw [hxs]
      exact Nat.mod_lt _ hB
    have hk2 : k < 2 := by
      rw [hk, Nat.div_lt_iff_lt_mul hA]
      omega
    have hl2 : l < 2 := by
      rw [hl, Nat.div_lt_iff_lt_mul hB]
      omega
    interval_cases k
    · interval_cases l
      · left
        omega
      · omega
    · interval_cases l
      · omega
      · right
        refine ⟨by omega, by omega⟩
  · rintro (hst | ⟨hst, ht0⟩)
    · subst hst
      refine ⟨0, hB, ?_⟩
      simp only [cyc, Nat.zero_add, Nat.mod_eq_of_lt (lt_of_lt_of_le ht hBA),
        Nat.mod_eq_of_lt ht]
    · refine ⟨B - t, by omega, ?_⟩
      have hBt : B - t + t = B := Nat.sub_add_cancel (le_of_lt ht)
      have hA' : B - t + s = A := by omega
      simp only [cyc, hBt, hA', Nat.mod_self, Nat.zero_add]

/-- A longer row whose shift is smaller than a shorter row's shift is column safe. -/
theorem cyclic_safe_lt {A B s t : ℕ} (hBA : B ≤ A) (hB : 0 < B) (hs : s < A) (ht : t < B)
    (hst : s < t) : ∀ j, j < B → cyc A s j ≠ cyc B t j := by
  intro j hj hcon
  rcases (cyclic_collision_iff hBA hB hs ht).mp ⟨j, hj, hcon⟩ with h | ⟨h, _⟩
  · omega
  · omega

/-- Two rows are column safe when the collision criterion fails. -/
theorem cyclic_safe_of_no_gap {A B s t : ℕ} (hBA : B ≤ A) (hB : 0 < B) (hs : s < A) (ht : t < B)
    (hne : ¬(s = t ∨ (s = t + (A - B) ∧ 0 < t))) : ∀ j, j < B → cyc A s j ≠ cyc B t j := by
  intro j hj hcon
  exact hne ((cyclic_collision_iff hBA hB hs ht).mp ⟨j, hj, hcon⟩)

/-! ## 2. `sortedParts` API -/

theorem sortedParts_length (m : Multiset ℕ) : (sortedParts m).length = m.card := by
  rw [← Multiset.coe_card]
  simp [sortedParts]

theorem sortedParts_getD_antitone (m : Multiset ℕ) {i i' : ℕ} (h : i ≤ i') :
    (sortedParts m).getD i' 0 ≤ (sortedParts m).getD i 0 := by
  set l := sortedParts m with hl
  have hp : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort ..
  by_cases hi' : i' < l.length
  · have hi : i < l.length := lt_of_le_of_lt h hi'
    rw [List.getD_eq_get l 0 ⟨i', hi'⟩, List.getD_eq_get l 0 ⟨i, hi⟩]
    exact hp.rel_get_of_le (by simpa using h)
  · have h0 : l.getD i' 0 = 0 := List.getD_eq_default l 0 (by omega)
    rw [h0]
    exact Nat.zero_le _

theorem sortedParts_getD_mem (m : Multiset ℕ) {i : ℕ} (hi : i < m.card) :
    (sortedParts m).getD i 0 ∈ m := by
  have hlen : i < (sortedParts m).length := by rw [sortedParts_length]; exact hi
  rw [List.getD_eq_get (sortedParts m) 0 ⟨i, hlen⟩]
  have hmem : (sortedParts m).get ⟨i, hlen⟩ ∈ (sortedParts m : Multiset ℕ) := List.get_mem _ _
  simpa [sortedParts] using hmem

theorem rowLen_eq_zero_of_card_le {m : Multiset ℕ} {i : ℕ} (h : m.card ≤ i) : rowLen m i = 0 := by
  have hlen : (sortedParts m).length ≤ i := by rw [sortedParts_length]; exact h
  simp only [rowLen]
  exact List.getD_eq_default (sortedParts m) 0 hlen

theorem rowLen_lt_card {m : Multiset ℕ} {i : ℕ} (hi : rowLen m i ≠ 0) : i < m.card := by
  by_contra hge
  exact hi (rowLen_eq_zero_of_card_le (by omega))

/-! ## 3. The assembly lemma -/

/-- Rows filled by cyclic shifts, pairwise column safe, give a Latin tableau. -/
theorem isLatin_of_cyclic_gen {m : Multiset ℕ} (s : ℕ → ℕ)
    (hc : ∀ i i' j, i < i' → rowLen m i ≠ 0 → rowLen m i' ≠ 0 → j < rowLen m i' →
      cyc (rowLen m i) (s i) j ≠ cyc (rowLen m i') (s i') j) :
    IsLatin m := by
  refine ⟨fun i j => cyc (rowLen m i) (s i) j, ?_, ?_⟩
  · intro i
    by_cases h0 : rowLen m i = 0
    · rw [h0]
      exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j),
        fun a ha _ _ _ => absurd ha (by simp)⟩
    · exact ⟨fun j _ => cyc_mem (Nat.pos_of_ne_zero h0), cyc_injOn (Nat.pos_of_ne_zero h0)⟩
  · intro i i' j hne hji hji'
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hc i i' j h (by omega) (by omega) hji'
    · exact (hc i' i j h (by omega) (by omega) hji).symm

/-! ## 4. Family 1: increasing shifts, the staircase condition -/

/-- **Every partition containing the staircase `(card, …, 1)` is Latin.**

Row `i` is the cyclic row of length `λᵢ` with shift `i`.  The hypothesis `λᵢ ≥ i+1` makes the shift
admissible, and for `i < i'` the longer row has the smaller shift, so the pair is column safe. -/
theorem latin_of_staircase {m : Multiset ℕ}
    (h : ∀ i, i < m.card → i + 1 ≤ rowLen m i) : IsLatin m := by
  refine isLatin_of_cyclic_gen (fun i => i) ?_
  intro i i' j hii hi hi' hj
  have hicard : i < m.card := rowLen_lt_card hi
  have hi'card : i' < m.card := rowLen_lt_card hi'
  have hs : i < rowLen m i := by have := h i hicard; omega
  have ht : i' < rowLen m i' := by have := h i' hi'card; omega
  have hBpos : 0 < rowLen m i' := by omega
  have hBA : rowLen m i' ≤ rowLen m i := sortedParts_getD_antitone m (le_of_lt hii)
  exact cyclic_safe_lt hBA hBpos hs ht hii j hj

/-- **A partition whose smallest part is at least its number of parts is Latin.** -/
theorem latin_of_min_ge_card {m : Multiset ℕ} (hmin : ∀ p ∈ m, m.card ≤ p) : IsLatin m :=
  latin_of_staircase fun i hi => by
    have hge := hmin _ (sortedParts_getD_mem m hi)
    simp only [rowLen]
    omega

/-! ## 5. Family 2: decreasing shifts -/

/-- **Decreasing shifts `card-1-i`.**  If `card ≤ λᵢ + i` (admissibility) and no row drop
`λᵢ - λ_{i'}` equals the index gap `i'-i` at positions `i' < card-1` (safety), the shape is
Latin. -/
theorem latin_of_down_shifts {m : Multiset ℕ}
    (hadm : ∀ i, i < m.card → m.card ≤ rowLen m i + i)
    (hdiag : ∀ i i', i < i' → i' < m.card - 1 → rowLen m i - rowLen m i' ≠ i' - i) :
    IsLatin m := by
  refine isLatin_of_cyclic_gen (fun i => m.card - 1 - i) ?_
  intro i i' j hii hi hi' hj
  have hicard : i < m.card := rowLen_lt_card hi
  have hi'card : i' < m.card := rowLen_lt_card hi'
  have hA : m.card ≤ rowLen m i + i := hadm i hicard
  have hB : m.card ≤ rowLen m i' + i' := hadm i' hi'card
  have hs : m.card - 1 - i < rowLen m i := by omega
  have ht : m.card - 1 - i' < rowLen m i' := by omega
  have hBpos : 0 < rowLen m i' := by omega
  have hBA : rowLen m i' ≤ rowLen m i := sortedParts_getD_antitone m (le_of_lt hii)
  refine cyclic_safe_of_no_gap hBA hBpos hs ht ?_ j hj
  rintro (hst | ⟨heq, ht0⟩)
  · omega
  have hi'lt : i' < m.card - 1 := by
    by_contra hge
    rw [Nat.sub_eq_zero_of_le (by omega : m.card - 1 ≤ i')] at ht0
    exact absurd ht0 (lt_irrefl 0)
  have hgap : rowLen m i - rowLen m i' = i' - i := by omega
  exact hdiag i i' hii hi'lt hgap

/-! ### The residuals and the assembly -/

/-- `R2.H2` restricted to partitions with at least five rows whose row lengths satisfy neither the
staircase condition `λᵢ ≥ i+1` (Family 1) nor the decreasing-shift conditions (Family 2). -/
def H1 : Prop :=
  ∀ (n : Nat) (lam : Nat.Partition n) (a : Nat),
    lam.parts.count a = 2 → (∀ b, b ≠ a → lam.parts.count b ≤ 1) →
    (∃ b, b ∈ lam.parts ∧ b < a) → 5 ≤ lam.parts.card →
    (¬ ∀ i, i < lam.parts.card → i + 1 ≤ rowLen lam.parts i) →
    (¬ ((∀ i, i < lam.parts.card → lam.parts.card ≤ rowLen lam.parts i + i) ∧
        (∀ i i', i < i' → i' < lam.parts.card - 1 →
          rowLen lam.parts i - rowLen lam.parts i' ≠ i' - i))) →
    IsWide lam.parts → IsLatin lam.parts

/-- `R2.H2` restricted to partitions with at most four rows whose row lengths satisfy neither the
staircase condition `λᵢ ≥ i+1` (Family 1) nor the decreasing-shift conditions (Family 2). -/
def H2 : Prop :=
  ∀ (n : Nat) (lam : Nat.Partition n) (a : Nat),
    lam.parts.count a = 2 → (∀ b, b ≠ a → lam.parts.count b ≤ 1) →
    (∃ b, b ∈ lam.parts ∧ b < a) → lam.parts.card ≤ 4 →
    (¬ ∀ i, i < lam.parts.card → i + 1 ≤ rowLen lam.parts i) →
    (¬ ((∀ i, i < lam.parts.card → lam.parts.card ≤ rowLen lam.parts i + i) ∧
        (∀ i i', i < i' → i' < lam.parts.card - 1 →
          rowLen lam.parts i - rowLen lam.parts i' ≠ i' - i))) →
    IsWide lam.parts → IsLatin lam.parts

theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2.H2 := by
  intro h1 h2 n lam a hcount huniq hsmall hw
  by_cases hst : ∀ i, i < lam.parts.card → i + 1 ≤ rowLen lam.parts i
  · exact latin_of_staircase hst
  by_cases hds : (∀ i, i < lam.parts.card → lam.parts.card ≤ rowLen lam.parts i + i) ∧
      (∀ i i', i < i' → i' < lam.parts.card - 1 →
        rowLen lam.parts i - rowLen lam.parts i' ≠ i' - i)
  · exact latin_of_down_shifts hds.1 hds.2
  by_cases h5 : 5 ≤ lam.parts.card
  · exact h1 n lam a hcount huniq hsmall h5 hst hds hw
  · exact h2 n lam a hcount huniq hsmall (by omega) hst hds hw

end OMA.R_opg_wide_partition_conjecture_R2_H2_R10
