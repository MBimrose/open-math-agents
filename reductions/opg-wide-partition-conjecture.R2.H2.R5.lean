import OMAReductions.R_opg_wide_partition_conjecture_R2
import Mathlib

-- Reduction opg-wide-partition-conjecture.R2.H2.R5 of step opg-wide-partition-conjecture.R2.H2
-- Credit: @MBimrose

/-!
# The maximum half of `opg-wide-partition-conjecture.R2.H2`, proved

`R2.H2`: a part `a` occurs exactly twice, every other part at most once, some part is smaller than
`a`, the partition is wide, hence Latin.

This file proves the ENTIRE case where `a` is the largest part, under one extra combinatorial
hypothesis: some length below `a` is missing.  The tableau is: put `(a, a-1, ..., 1)` on the first
`a`-row and its cyclic shift by `t` on the second, where `a - t` is the missing length, and put
`(L, L-1, ..., 1)` on every other row of length `L`.  The only length that can hit the shifted row is
`L = a - t`, which is missing; so the filling is Latin.

Earlier files in this lane only reached this under the extra hypothesis `a - 2 ∉ parts`, which is the
`t = 2` instance; the shift is an artefact of the witness, not a real constraint.

Two residual hypotheses:

* `H1`: `a` is the largest part and some length `m` with `1 <= m < a` does not occur;
* `H2`: either some part exceeds `a`, or `a` is the largest part and every length below `a` occurs.

`H2`'s second disjunct is the shape `(a, a, a-1, ..., 1)`, which is NOT wide (its conjugate
`(a+1, a, ..., 2)` already breaks the first prefix, so `#parts <= max` fails), hence vacuous — but it
is left as a hypothesis rather than proved here.  So this reduction's real residue is
`a` is not the largest part.

Prior art: the `t = 2` case is Theorem 3.2 of arXiv:2610.29291v1 (one part of multiplicity two with a
missing length).  The `t = a - m` shift is the same idea with the shift pushed to the missing length;
no novelty is claimed for it.
-/

namespace OMA.R_opg_wide_partition_conjecture_R2_H2_R5


open OMA.S_opg_wide_partition_conjecture

/-! ### Elementary counting facts for lists -/

/-- Two distinct positions holding the same value force that value to occur at least twice. -/
private lemma two_le_count_of_lt {l : List ℕ} {x i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (hij : i < j) (hx : l[i] = x) (hy : l[j] = x) : 2 ≤ l.count x := by
  have hsplit : l.count x = (l.take j).count x + (l.drop j).count x := by
    rw [← List.count_append, List.take_append_drop]
  have h1 : 1 ≤ (l.take j).count x := by
    rw [List.one_le_count_iff]
    have hlen : i < (l.take j).length := by rw [List.length_take]; omega
    have hval : (l.take j)[i] = x := by rw [List.getElem_take]; exact hx
    exact hval ▸ List.getElem_mem hlen
  have h2 : 1 ≤ (l.drop j).count x := by
    rw [List.one_le_count_iff]
    have hlen : 0 < (l.drop j).length := by rw [List.length_drop]; omega
    have hval : (l.drop j)[0] = x := by rw [List.getElem_drop]; simpa using hy
    exact hval ▸ List.getElem_mem hlen
  omega

/-- Three distinct positions holding the same value force that value to occur at least three
times. -/
private lemma three_le_count_of_lt {l : List ℕ} {x i j k : ℕ} (hi : i < l.length)
    (hj : j < l.length) (hk : k < l.length) (hij : i < j) (hjk : j < k) (hx : l[i] = x)
    (hy : l[j] = x) (hz : l[k] = x) : 3 ≤ l.count x := by
  have hsplit : l.count x = (l.take k).count x + (l.drop k).count x := by
    rw [← List.count_append, List.take_append_drop]
  have h3 : 2 ≤ (l.take k).count x := by
    refine two_le_count_of_lt ?_ ?_ hij ?_ ?_
    · rw [List.length_take]; omega
    · rw [List.length_take]; omega
    · rw [List.getElem_take]; exact hx
    · rw [List.getElem_take]; exact hy
  have h1 : 1 ≤ (l.drop k).count x := by
    rw [List.one_le_count_iff]
    have hlen : 0 < (l.drop k).length := by rw [List.length_drop]; omega
    have hval : (l.drop k)[0] = x := by rw [List.getElem_drop]; simpa using hz
    exact hval ▸ List.getElem_mem hlen
  omega

/-- A nonzero row length means that the row index is a real position of the sorted list. -/
private lemma lt_length_of_rowLen_pos {m : Multiset ℕ} {i : ℕ} (h : 0 < rowLen m i) :
    i < (sortedParts m).length := by
  by_contra hle
  have hle' : (sortedParts m).length ≤ i := Nat.le_of_not_lt hle
  have h0 : rowLen m i = 0 := by
    simpa [rowLen] using List.getD_eq_default (sortedParts m) 0 hle'
  omega

/-! ### The shift modulo `a` -/

/-- For `j + t < a` the shift is the ordinary one. -/
private lemma mod_shift_of_lt {a j t : ℕ} (h : j + t < a) : (j + t) % a = j + t :=
  Nat.mod_eq_of_lt h

/-- For `j < a`, `t < a` and `a ≤ j + t` the residue `(j + t) % a` is `j + t - a`. -/
private lemma mod_shift_of_le {a j t : ℕ} (hj : j < a) (htlt : t < a) (h : a ≤ j + t) :
    (j + t) % a = j + t - a := by
  have h1 : j + t - a < a := by omega
  have h2 : j + t = a + (j + t - a) := by omega
  conv_lhs => rw [h2]
  rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h1]

/-- A shift by a nonzero amount smaller than `a` changes every entry of the first `a`-row. -/
private lemma shift_ne_self {a j t : ℕ} (ht : 1 ≤ t) (htlt : t < a) (hj : j < a) :
    a - (j + t) % a ≠ a - j := by
  intro heq
  have hmod : (j + t) % a < a := Nat.mod_lt _ (by omega)
  have hrj : (j + t) % a = j := by omega
  rcases lt_or_ge (j + t) a with hlt | hge
  · rw [mod_shift_of_lt hlt] at hrj
    omega
  · rw [mod_shift_of_le hj htlt hge] at hrj
    omega

/-- The shift `j ↦ a - (j + t) % a` is injective on `{j | j < a}`. -/
private lemma shift_inj {a j j' t : ℕ} (hj : j < a) (hj' : j' < a)
    (h : a - (j + t) % a = a - (j' + t) % a) : j = j' := by
  have h1 : (j + t) % a < a := Nat.mod_lt _ (by omega)
  have h2 : (j' + t) % a < a := Nat.mod_lt _ (by omega)
  have hm : (j + t) % a = (j' + t) % a := by omega
  have hme : j ≡ j' [MOD a] := by
    refine Nat.ModEq.add_right_cancel (Nat.ModEq.refl t) ?_
    exact hm
  exact Nat.ModEq.eq_of_lt_of_lt hme hj hj'

/-- Subtracting the same number from a common bound is injective below that bound. -/
private lemma sub_self_left_inj {b j j' : ℕ} (hj : j < b) (hj' : j' < b) (h : b - j = b - j') :
    j = j' := by omega

/-- Subtracting the same number from two bounds above it recovers the bounds. -/
private lemma eq_of_self_sub_eq {a b j : ℕ} (hja : j < a) (hjb : j < b) (h : a - j = b - j) :
    a = b := by omega

/-- A plain row `(L, L-1, …, 1)` differs from the shifted row of length `a`, unless `L = a - t`
(small shift) or `L = 2a - t` (large shift, impossible for a row length). -/
private lemma plain_ne_shift {a L j t : ℕ} (hLa : L ≤ a) (hLne : L ≠ a) (hLnet : L ≠ a - t)
    (hjL : j < L) (hja : j < a) (ht : 1 ≤ t) (htlt : t < a) :
    L - j ≠ a - (j + t) % a := by
  intro heq
  have hLlt : L < a := by omega
  have hmod : (j + t) % a < a := Nat.mod_lt _ (by omega)
  rcases lt_or_ge (j + t) a with hlt | hge
  · rw [mod_shift_of_lt hlt] at heq
    exact hLnet (by omega)
  · rw [mod_shift_of_le hja htlt hge] at heq
    omega

/-! ### The explicit filling -/

/-- The candidate tableau: the first row of length `a` is `(a, a-1, …, 1)`, the second one is
shifted by `t`, every other row of length `L` is `(L, L-1, …, 1)`. -/
private def fill (m : Multiset ℕ) (a t i j : ℕ) : ℕ :=
  if rowLen m i = a then
    (if ∃ i' : ℕ, i' < i ∧ rowLen m i' = a then a - (j + t) % a else a - j)
  else rowLen m i - j

/-- Value of `fill` in a row of length `a` that comes after another such row. -/
private lemma fill_shift {m : Multiset ℕ} {a t i j : ℕ} (hb : rowLen m i = a)
    (hf : ∃ i' : ℕ, i' < i ∧ rowLen m i' = a) : fill m a t i j = a - (j + t) % a := by
  simp only [fill, if_pos hb, if_pos hf]

/-- Value of `fill` in the first row of length `a`. -/
private lemma fill_plain_a {m : Multiset ℕ} {a t i j : ℕ} (hb : rowLen m i = a)
    (hf : ¬ (∃ i' : ℕ, i' < i ∧ rowLen m i' = a)) : fill m a t i j = a - j := by
  simp only [fill, if_pos hb, if_neg hf]

/-- Value of `fill` in a row of length different from `a`. -/
private lemma fill_plain {m : Multiset ℕ} {a t i j : ℕ} (hb : rowLen m i ≠ a) :
    fill m a t i j = rowLen m i - j := by
  simp only [fill, if_neg hb]

/-! ### The Latin filling for a doubled maximum and a missing length -/

theorem isLatin_of_doubled_max_missing {m : Multiset ℕ} {a t : ℕ}
    (ha : 3 ≤ a) (ht : 1 ≤ t) (htlt : t < a)
    (hmax : ∀ p ∈ m, p ≤ a) (hcount : m.count a = 2)
    (hsimple : ∀ p ∈ m, p ≠ a → m.count p = 1)
    (hmissing : m.count (a - t) = 0) : IsLatin m := by
  classical
  have hcoe : (↑(sortedParts m) : Multiset ℕ) = m := Multiset.sort_eq m (· ≥ ·)
  have hcount_of : ∀ p : ℕ, (sortedParts m).count p = m.count p := by
    intro p
    rw [← Multiset.coe_count, hcoe]
  have hmemL : ∀ p : ℕ, p ∈ sortedParts m ↔ p ∈ m := fun p =>
    Multiset.mem_sort (s := m) (· ≥ ·)
  -- the missing length does not occur in `m`
  have hnotmem : a - t ∉ m := Multiset.count_eq_zero.mp hmissing
  -- the value `a` occurs exactly twice, every other occurring value exactly once
  have hcount_a : (sortedParts m).count a = 2 := by rw [hcount_of]; exact hcount
  have hcount_ne : ∀ p : ℕ, p ∈ m → p ≠ a → (sortedParts m).count p = 1 := by
    intro p hp hpa
    rw [hcount_of]; exact hsimple p hp hpa
  -- the entry of the sorted list at a real position is the row length
  have hgetD : ∀ (i : ℕ) (hi : i < (sortedParts m).length),
      (sortedParts m)[i]'hi = rowLen m i := by
    intro i hi
    exact (List.getD_eq_getElem (sortedParts m) 0 hi).symm
  -- a row of length `a` is a real position of the sorted list, and its entry is `a`
  have hrowLen_a_lt : ∀ i : ℕ, rowLen m i = a → i < (sortedParts m).length := by
    intro i hi
    exact lt_length_of_rowLen_pos (by omega)
  have hrowLen_a_get : ∀ (i : ℕ) (hi : i < (sortedParts m).length), rowLen m i = a →
      (sortedParts m)[i]'hi = a := by
    intro i hi h
    rw [hgetD i hi]
    exact h
  -- a row of positive length labels an element of `m`
  have hrowLen_mem : ∀ i : ℕ, 0 < rowLen m i → rowLen m i ∈ m := by
    intro i hpos
    have hlt : i < (sortedParts m).length := lt_length_of_rowLen_pos hpos
    rw [← hgetD i hlt]
    exact (hmemL _).mp (List.getElem_mem hlt)
  -- there are at most two rows of length `a`
  have hno3 : ∀ i j k : ℕ, i < j → j < k →
      ¬ (rowLen m i = a ∧ rowLen m j = a ∧ rowLen m k = a) := by
    intro i j k hij hjk hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have hi := hrowLen_a_lt i h1
    have hj := hrowLen_a_lt j h2
    have hk := hrowLen_a_lt k h3
    have h3le : 3 ≤ (sortedParts m).count a :=
      three_le_count_of_lt hi hj hk hij hjk (hrowLen_a_get i hi h1) (hrowLen_a_get j hj h2)
        (hrowLen_a_get k hk h3)
    omega
  refine ⟨fill m a t, ?_, ?_⟩
  · -- rows: each row is a permutation of `1 .. λ_i`
    intro i
    constructor
    · intro j hj
      have hmod : (j + t) % a < a := Nat.mod_lt _ (by omega)
      by_cases hb : rowLen m i = a
      · by_cases hf : ∃ i' : ℕ, i' < i ∧ rowLen m i' = a
        · rw [fill_shift hb hf]
          simp only [Finset.mem_Icc]
          omega
        · rw [fill_plain_a hb hf]
          simp only [Finset.mem_Icc]
          omega
      · rw [fill_plain hb]
        simp only [Finset.mem_Icc]
        omega
    · simp only [Set.InjOn]
      intro j hj j' hj' hT
      simp only [Set.mem_Iio] at hj hj'
      by_cases hb : rowLen m i = a
      · by_cases hf : ∃ i' : ℕ, i' < i ∧ rowLen m i' = a
        · simp only [fill_shift hb hf] at hT
          exact shift_inj (by omega) (by omega) hT
        · simp only [fill_plain_a hb hf] at hT
          exact sub_self_left_inj (b := a) (j := j) (j' := j')
            (Nat.lt_of_lt_of_le hj (le_of_eq hb))
            (Nat.lt_of_lt_of_le hj' (le_of_eq hb)) hT
      · simp only [fill_plain hb] at hT
        exact sub_self_left_inj hj hj' hT
  · -- columns: two cells in the same column get different entries
    intro i i' j hne' hji hji'
    by_cases hb : rowLen m i = a
    · by_cases hb' : rowLen m i' = a
      · -- both rows have length `a`: at most one of them is shifted
        by_cases hf : ∃ k : ℕ, k < i ∧ rowLen m k = a
        · by_cases hf' : ∃ k : ℕ, k < i' ∧ rowLen m k = a
          · -- three rows of length `a` would contradict `m.count a = 2`
            obtain ⟨k, hk, hka⟩ := hf
            obtain ⟨k', hk', hk'a⟩ := hf'
            rcases lt_or_gt_of_ne hne' with hii | hii
            · exact absurd ⟨hka, hb, hb'⟩ (hno3 k i i' hk hii)
            · exact absurd ⟨hk'a, hb', hb⟩ (hno3 k' i' i hk' hii)
          · -- `i` shifted, `i'` unshifted
            rw [fill_shift hb hf, fill_plain_a hb' hf']
            exact shift_ne_self ht htlt (by omega)
        · by_cases hf' : ∃ k : ℕ, k < i' ∧ rowLen m k = a
          · -- `i` unshifted, `i'` shifted
            rw [fill_plain_a hb hf, fill_shift hb' hf']
            exact fun h => shift_ne_self ht htlt (by omega) h.symm
          · -- neither is shifted: impossible, the other row of length `a` comes first
            exfalso
            rcases lt_or_gt_of_ne hne' with hii | hii
            · exact hf' ⟨i, hii, hb⟩
            · exact hf ⟨i', hii, hb'⟩
      · -- `i` has length `a`, `i'` does not
        have hLi' : rowLen m i' ∈ m := hrowLen_mem i' (by omega)
        have hLnet : rowLen m i' ≠ a - t := by
          intro hL
          exact hnotmem (hL ▸ hLi')
        by_cases hf : ∃ k : ℕ, k < i ∧ rowLen m k = a
        · -- `i` shifted, `i'` plain
          rw [fill_shift hb hf, fill_plain hb']
          exact fun h => plain_ne_shift (hmax _ hLi') hb' hLnet (by omega) (by omega) ht htlt
            h.symm
        · -- `i` unshifted, `i'` plain
          rw [fill_plain_a hb hf, fill_plain hb']
          intro heq
          exact hb' (eq_of_self_sub_eq (a := a) (b := rowLen m i') (j := j)
            (Nat.lt_of_lt_of_le hji (le_of_eq hb)) hji' heq).symm
    · by_cases hb' : rowLen m i' = a
      · -- `i` plain, `i'` has length `a`
        have hLi : rowLen m i ∈ m := hrowLen_mem i (by omega)
        have hLnet : rowLen m i ≠ a - t := by
          intro hL
          exact hnotmem (hL ▸ hLi)
        by_cases hf' : ∃ k : ℕ, k < i' ∧ rowLen m k = a
        · -- `i` plain, `i'` shifted
          rw [fill_plain hb, fill_shift hb' hf']
          exact plain_ne_shift (hmax _ hLi) hb hLnet (by omega) (by omega) ht htlt
        · -- `i` plain, `i'` unshifted of length `a`
          rw [fill_plain hb, fill_plain_a hb' hf']
          intro heq
          exact hb (eq_of_self_sub_eq (a := rowLen m i) (b := a) (j := j) hji
            (Nat.lt_of_lt_of_le hji' (le_of_eq hb')) heq)
      · -- both plain: the two row lengths are different, since every value except `a` occurs once
        rw [fill_plain hb, fill_plain hb']
        have hLi : rowLen m i ∈ m := hrowLen_mem i (by omega)
        have hne1 : rowLen m i ≠ rowLen m i' := by
          intro heq
          have hi : i < (sortedParts m).length := lt_length_of_rowLen_pos (by omega)
          have hi' : i' < (sortedParts m).length := lt_length_of_rowLen_pos (by omega)
          have hgi : (sortedParts m)[i]'hi = rowLen m i := hgetD i hi
          have hgi' : (sortedParts m)[i']'hi' = rowLen m i := by
            rw [hgetD i' hi']
            exact heq.symm
          have hcnt : (sortedParts m).count (rowLen m i) = 1 :=
            hcount_ne (rowLen m i) hLi hb
          rcases lt_or_gt_of_ne hne' with hlt | hlt
          · have := two_le_count_of_lt hi hi' hlt hgi hgi'
            omega
          · have := two_le_count_of_lt hi' hi hlt hgi' hgi
            omega
        intro heq
        exact hne1 (eq_of_self_sub_eq hji hji' heq)

/-- `R2.H2` with the doubled part `a` at the maximum and a missing length below `a`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ),
    lam.parts.count a = 2 →
    (∀ b, b ≠ a → lam.parts.count b ≤ 1) →
    (∃ b ∈ lam.parts, b < a) →
    (∀ p ∈ lam.parts, p ≤ a) →
    (∃ m, 1 ≤ m ∧ m < a ∧ lam.parts.count m = 0) →
    IsWide lam.parts → IsLatin lam.parts

/-- `R2.H2` with either a part above the doubled part, or the doubled part maximal with all lengths
below it present (the shape `(a, a, a-1, ..., 1)`, which is not wide). -/
def H2 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ),
    lam.parts.count a = 2 →
    (∀ b, b ≠ a → lam.parts.count b ≤ 1) →
    (∃ b ∈ lam.parts, b < a) →
    ((∃ p ∈ lam.parts, a < p) ∨
      ((∀ p ∈ lam.parts, p ≤ a) ∧ ∀ m, 1 ≤ m → m < a → 1 ≤ lam.parts.count m)) →
    IsWide lam.parts → IsLatin lam.parts

theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2.H2 := by
  intro h1 h2 n lam a hcount hsimple hsmall hw
  by_cases habove : ∃ p ∈ lam.parts, a < p
  · exact h2 n lam a hcount hsimple hsmall (Or.inl habove) hw
  · have hmax : ∀ p ∈ lam.parts, p ≤ a := fun p hp =>
      Nat.le_of_not_lt fun hlt => habove ⟨p, hp, hlt⟩
    by_cases hmiss : ∃ m, 1 ≤ m ∧ m < a ∧ lam.parts.count m = 0
    · exact h1 n lam a hcount hsimple hsmall hmax hmiss hw
    · refine h2 n lam a hcount hsimple hsmall (Or.inr ⟨hmax, ?_⟩) hw
      intro m hm1 hmlt
      by_contra hzero
      exact hmiss ⟨m, hm1, hmlt, by omega⟩

end OMA.R_opg_wide_partition_conjecture_R2_H2_R5
