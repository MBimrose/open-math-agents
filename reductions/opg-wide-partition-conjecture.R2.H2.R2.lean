import OMAReductions.R_opg_wide_partition_conjecture_R2

/-!
# Splitting the unique-repeated-nonminimal case of the wide partition conjecture

The open step `opg-wide-partition-conjecture.R2.H2` asks: a partition of `n` whose parts are all
simple except one part `a` of multiplicity exactly two, with some part `b < a`, that is wide, is
Latin. This file removes one infinite family from that step and leaves two smaller statements.

The family removed here (proved below, unconditionally, no wideness hypothesis):

* `a` is the **largest** part, it occurs exactly twice, every other part occurs exactly once and
  no other part equals `a - 2` (with `3 ≤ a`). Then the partition is Latin.

Witness tableau (rows taken from `sortedParts`, i.e. weakly decreasing; row `i` has length
`rowLen lam i`): the first row of length `a` is `(a, a-1, ..., 1)`, the second row of length `a`
is the cyclic shift `(a-2, a-3, ..., 1, a, a-1)`, and every other row, of length `L`, is
`(L, L-1, ..., 1)`. Each row is a permutation of `1..(its length)`. Two rows of different
lengths `L ≠ L'` with `L, L' ≠ a` cannot agree in a column because `L - j ≠ L' - j`; an
`a`-row and an `L`-row with `L < a` agree only if `L = a - 2` (shift by two) or `L = a`
(shift zero), and `L ≥ 2a - 2 > a` is excluded by maximality of `a`; the two `a`-rows differ in
every column because their shifts differ by `2` and `a ≥ 3`.

The two remaining hypotheses are:

* `H1`: the same case when `a` is still the largest part and either `a < 3` or a part `a - 2`
  does occur (for `a = 3`, `a - 2 = 1` is the smallest part and the shapes `(3,3,1)` live).
* `H2`: the same case when `a` is not the largest part (some part exceeds `a`).

Nothing here is a proof of the wide partition conjecture.
-/

-- Credit: @MBimrose (reduction and split)

-- Literature note (checked 2026-12-12): this family is not new. Daugherty-Fahnesock-Huxtable-
-- Larson-Al Munayes-Peacock, arXiv:2610.29291v1 section 3, Theorem 3.2 covers one part `i` of
-- multiplicity exactly two with a missing length `m < i` such that `m + i` is not a part; with
-- `i` the largest part and `m = i - 2` both conditions reduce to `i - 2` not being a part, which
-- is the family proved below. The proof here is our own (cyclic-shift rows), not a port of
-- theirs, and it is used only as in-file content of this reduction. In particular `H1` below is
-- NOT the open core: Theorem 3.2 covers every partition whose doubled part is the largest one
-- and that is missing some smaller part, and a partition with a doubled largest part `a` that is
-- missing no smaller part is `(a, a, a-1, ..., 1)`, which has `a + 1` rows and is therefore not
-- wide. The genuine open core of the step is `H2`: the doubled part is not the largest part.
namespace OMA.R_opg_wide_partition_conjecture_R2_H2_R2

open OMA.S_opg_wide_partition_conjecture

/-! ## The doubled maximum part family -/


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

/-! ### The two shifts modulo `a` -/

/-- For `j + 2 < a` the shift is the ordinary one. -/
private lemma mod_two_of_lt {a j : ℕ} (h : j + 2 < a) : (j + 2) % a = j + 2 :=
  Nat.mod_eq_of_lt h

/-- For `j < a ≤ j + 2 < 2 a` the residue `(j + 2) % a` is `j + 2 - a`. -/
private lemma mod_two_of_le {a j : ℕ} (ha : 2 ≤ a) (hj : j < a) (h : a ≤ j + 2) :
    (j + 2) % a = j + 2 - a := by
  have h1 : j + 2 - a < a := by omega
  have h2 : j + 2 = a + (j + 2 - a) := by omega
  conv_lhs => rw [h2]
  rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h1]

/-- The shifted row differs from the unshifted one; here `3 ≤ a` is needed. -/
private lemma shift_ne_self {a j : ℕ} (ha : 3 ≤ a) (hj : j < a) : a - (j + 2) % a ≠ a - j := by
  intro heq
  have hmod : (j + 2) % a < a := Nat.mod_lt _ (by omega)
  have hrj : (j + 2) % a = j := by omega
  rcases lt_or_ge (j + 2) a with hlt | hge
  · rw [mod_two_of_lt hlt] at hrj
    omega
  · rw [mod_two_of_le (by omega) hj hge] at hrj
    omega

/-- The shift `j ↦ a - (j + 2) % a` is injective on `{j | j < a}`. -/
private lemma shift_inj {a j j' : ℕ} (ha : 3 ≤ a) (hj : j < a) (hj' : j' < a)
    (h : a - (j + 2) % a = a - (j' + 2) % a) : j = j' := by
  have h1 : (j + 2) % a < a := Nat.mod_lt _ (by omega)
  have h2 : (j' + 2) % a < a := Nat.mod_lt _ (by omega)
  have hm : (j + 2) % a = (j' + 2) % a := by omega
  have hme : j ≡ j' [MOD a] := by
    refine Nat.ModEq.add_right_cancel (Nat.ModEq.refl 2) ?_
    exact hm
  exact Nat.ModEq.eq_of_lt_of_lt hme hj hj'

/-- Subtracting the same number from a common bound is injective below that bound. -/
private lemma sub_self_left_inj {b j j' : ℕ} (hj : j < b) (hj' : j' < b) (h : b - j = b - j') :
    j = j' := by omega

/-- Subtracting the same number from two bounds above it recovers the bounds. -/
private lemma eq_of_self_sub_eq {a b j : ℕ} (hja : j < a) (hjb : j < b) (h : a - j = b - j) :
    a = b := by omega

/-- A plain row `(L, L-1, …, 1)` differs from the shifted row of length `a`, unless `L = a - 2`. -/
private lemma plain_ne_shift {a L j : ℕ} (ha : 3 ≤ a) (hLa : L ≤ a) (hLne : L ≠ a)
    (hLne2 : L ≠ a - 2) (hjL : j < L) (hja : j < a) : L - j ≠ a - (j + 2) % a := by
  intro heq
  have hLlt : L < a := by omega
  have hmod : (j + 2) % a < a := Nat.mod_lt _ (by omega)
  rcases lt_or_ge (j + 2) a with hlt | hge
  · rw [mod_two_of_lt hlt] at heq
    omega
  · rw [mod_two_of_le (by omega) hja hge] at heq
    have hr2 : j + 2 - a = 0 ∨ j + 2 - a = 1 := by omega
    rcases hr2 with h0 | h1
    · rw [h0] at heq
      omega
    · rw [h1] at heq
      omega

/-! ### The explicit filling -/

/-- The candidate tableau: the first row of length `a` is `(a, a-1, …, 1)`, the second one is
shifted by two, every other row of length `L` is `(L, L-1, …, 1)`. -/
private def fill (m : Multiset ℕ) (a : ℕ) (i j : ℕ) : ℕ :=
  if rowLen m i = a then
    (if ∃ i' : ℕ, i' < i ∧ rowLen m i' = a then a - (j + 2) % a else a - j)
  else rowLen m i - j

/-- Value of `fill` in a row of length `a` that comes after another such row. -/
private lemma fill_shift {m : Multiset ℕ} {a i : ℕ} {j : ℕ} (hb : rowLen m i = a)
    (hf : ∃ i' : ℕ, i' < i ∧ rowLen m i' = a) : fill m a i j = a - (j + 2) % a := by
  simp only [fill, if_pos hb, if_pos hf]

/-- Value of `fill` in the first row of length `a`. -/
private lemma fill_plain_a {m : Multiset ℕ} {a i : ℕ} {j : ℕ} (hb : rowLen m i = a)
    (hf : ¬ (∃ i' : ℕ, i' < i ∧ rowLen m i' = a)) : fill m a i j = a - j := by
  simp only [fill, if_pos hb, if_neg hf]

/-- Value of `fill` in a row of length different from `a`. -/
private lemma fill_plain {m : Multiset ℕ} {a i : ℕ} {j : ℕ} (hb : rowLen m i ≠ a) :
    fill m a i j = rowLen m i - j := by
  simp only [fill, if_neg hb]

theorem isLatin_of_doubled_max {m : Multiset ℕ} {a : ℕ}
    (ha : 3 ≤ a) (hmax : ∀ p ∈ m, p ≤ a) (hcount : m.count a = 2)
    (hsimple : ∀ p ∈ m, p ≠ a → m.count p = 1)
    (hne : ∀ p ∈ m, p ≠ a → p ≠ a - 2) : IsLatin m := by
  classical
  have hcoe : (↑(sortedParts m) : Multiset ℕ) = m := Multiset.sort_eq m (· ≥ ·)
  have hcount_of : ∀ p : ℕ, (sortedParts m).count p = m.count p := by
    intro p
    rw [← Multiset.coe_count, hcoe]
  have hmemL : ∀ p : ℕ, p ∈ sortedParts m ↔ p ∈ m := fun p =>
    Multiset.mem_sort (s := m) (· ≥ ·)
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
  refine ⟨fill m a, ?_, ?_⟩
  · -- rows: each row is a permutation of `1 .. λ_i`
    intro i
    constructor
    · intro j hj
      have hmod : (j + 2) % a < a := Nat.mod_lt _ (by omega)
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
          exact shift_inj ha (by omega) (by omega) hT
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
      · -- both rows have length `a`: at most one of them is shifted by two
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
            exact shift_ne_self ha (by omega)
        · by_cases hf' : ∃ k : ℕ, k < i' ∧ rowLen m k = a
          · -- `i` unshifted, `i'` shifted
            rw [fill_plain_a hb hf, fill_shift hb' hf']
            exact fun h => shift_ne_self ha (by omega) h.symm
          · -- neither is shifted: impossible, the other row of length `a` comes first
            exfalso
            rcases lt_or_gt_of_ne hne' with hii | hii
            · exact hf' ⟨i, hii, hb⟩
            · exact hf ⟨i', hii, hb'⟩
      · -- `i` has length `a`, `i'` does not
        by_cases hf : ∃ k : ℕ, k < i ∧ rowLen m k = a
        · -- `i` shifted, `i'` plain
          rw [fill_shift hb hf, fill_plain hb']
          exact fun h => plain_ne_shift ha (hmax _ (hrowLen_mem i' (by omega))) hb'
            (hne _ (hrowLen_mem i' (by omega)) hb') (by omega) (by omega) h.symm
        · -- `i` unshifted, `i'` plain
          rw [fill_plain_a hb hf, fill_plain hb']
          intro heq
          exact hb' (eq_of_self_sub_eq (a := a) (b := rowLen m i') (j := j)
            (Nat.lt_of_lt_of_le hji (le_of_eq hb)) hji' heq).symm
    · by_cases hb' : rowLen m i' = a
      · by_cases hf' : ∃ k : ℕ, k < i' ∧ rowLen m k = a
        · -- `i` plain, `i'` shifted
          rw [fill_plain hb, fill_shift hb' hf']
          exact plain_ne_shift ha (hmax _ (hrowLen_mem i (by omega))) hb
            (hne _ (hrowLen_mem i (by omega)) hb) (by omega) (by omega)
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

/-! ## The two remaining statements -/

/-- The doubled part is the largest part and the partition is not in the family removed above:
either `a < 3`, or some part equals `a - 2`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ),
    lam.parts.count a = 2 → (∀ b ≠ a, lam.parts.count b ≤ 1) →
    (∃ b ∈ lam.parts, b < a) →
    (∀ p ∈ lam.parts, p ≤ a) →
    ¬(3 ≤ a ∧ ∀ p ∈ lam.parts, p ≠ a - 2) →
    IsWide lam.parts → IsLatin lam.parts

/-- The doubled part is not the largest part. -/
def H2 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (a : ℕ),
    lam.parts.count a = 2 → (∀ b ≠ a, lam.parts.count b ≤ 1) →
    (∃ b ∈ lam.parts, b < a) →
    (∃ p ∈ lam.parts, a < p) →
    IsWide lam.parts → IsLatin lam.parts

theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2.H2 := by
  intro h1 h2 n lam a hcount hsimple hlt hw
  by_cases hex : ∃ p ∈ lam.parts, a < p
  · exact h2 n lam a hcount hsimple hlt hex hw
  · push Not at hex
    by_cases hF1 : 3 ≤ a ∧ ∀ p ∈ lam.parts, p ≠ a - 2
    · obtain ⟨ha3, hne⟩ := hF1
      exact isLatin_of_doubled_max ha3 hex hcount
        (fun p hp hpa => by
          have hle := hsimple p hpa
          have hpos : 1 ≤ lam.parts.count p := Multiset.count_pos.mpr hp
          omega)
        (fun p hp _ => hne p hp)
    · exact h1 n lam a hcount hsimple hlt hex hF1 hw

end OMA.R_opg_wide_partition_conjecture_R2_H2_R2
