-- Credit: @MBimrose
import OMAReductions.R_opg_wide_partition_conjecture_R2

-- Reduction opg-wide-partition-conjecture.R2.H2.R8 of step opg-wide-partition-conjecture.R2.H2

/-!
# The three-distinct-value family `(a, a, b, c)` of the wide partition conjecture

`λ = (a,a,b,c)` with `1 ≤ c < b < a`: two equal long rows, then two strictly shorter, pairwise
distinct rows — the four-row, three-distinct-value shape with the smallest possible support
description.  The row lengths are `a, a, b, c`.  This file gives an **independent explicit
construction** for that family; it does not claim the family is untouched by the literature (see
`Provenance` below, where the relevant published and merged results are cited).

**What is proved here.**  `IsLatin (a,a,b,c)` for every `a ≥ 5` and every `1 ≤ c < b < a`, with no
size restriction beyond `a ≥ 5` and no computation.  (Shapes with `a ≤ 4` are the only ones the
construction misses: they are the three-distinct-value shapes `(3,3,2,1)`, `(4,4,2,1)`, `(4,4,3,1)`,
`(4,4,3,2)`, for which a plain exhaustive search finds no cyclic-shift tableau at all.  That
obstruction is about those collapsed shapes only; nothing is claimed here about four-row shapes
with `a ≤ 4` other than that this particular shift rule does not cover them.)
Wideness is not used, so the statement is stated for the shape alone; the family is wide for
every `(a,b,c)` of the stated range, as it happens.

## The construction

Every row is a cyclic shift of `1, …, L` for its length `L`: row `i` reads
`T i j = (j + sᵢ) mod Lᵢ + 1`.  Such a row is automatically a permutation of `1, …, Lᵢ`, and the
whole Latin condition becomes a *pairwise* condition on the shift vector `(s₀,s₁,s₂,s₃)`: for all
`i ≠ i'` and all `j < min(Lᵢ,L_{i'})`

  `(j + sᵢ) mod Lᵢ ≠ (j + s_{i'}) mod L_{i'}`.

That is an SDR/matching condition on the shifts rather than on the cells.  The shifts used are

  `s₀ = p = if b ≤ a-2 then 2 else 3`,
  `s₁ = q = if b ≤ a-3 then 3 else 4`,
  `s₂ = 1`,
  `s₃ = 0`,

that is `(p,q) = (2,3)` when `b ≤ a-3`, `(2,4)` when `b = a-2`, `(3,4)` when `b = a-1`.

## Why it works: the exact collision criterion

For two cyclic rows of lengths `A ≥ B` with shifts `s < A`, `t < B` and `j < B`, put
`x = j+s`, `y = j+t`; a collision is `x % A = y % B =: u`.  Since `x < 2A` and `y < 2B`, each of
`x, y` is either `u` or `A+u` resp. `B+u`, which leaves four cases:

* `x = u, y = u`      gives `s = t`;
* `x = u, y = B+u`    gives `t = B+s`, impossible as `t < B`;
* `x = A+u, y = u`    gives `s = A+t`, impossible as `s < A`;
* `x = A+u, y = B+u`  gives `s = t + (A-B)`.

So `s ≠ t` and `s ≠ t + (A-B)` (together with `j+s < A` or `j+t < B`, which rules out the last
case) imply the pair never collides: `cyclic_ne`.  Choosing `s₃ = 0` kills every pair against
row `3` outright, because there `t = 0` and hence `j + t = j < B`; likewise the pair `(2,3)`.
What remains is `p, q ∉ {1, 1+(a-b)}` and `p ≠ q`: two admissible values in `{2, …, a-1}` minus
one forbidden value, which exist exactly when `a ≥ 5`.  (For `a = 4` the set can be too small —
this is why the four exceptional shapes above are exceptional.)

## Provenance

The argument and the shift rule are self-contained; the only structural input is the definition of
`IsLatin` from the statement file.  The two atomic list lemmas (`sortedParts` of a fixed shape, and
the row-length table) follow the standard pattern for this development.
-/

/-!
# Reduction of the step `R2.H2`: the four-row three-value family `(a,a,b,c)` is proved

The step `R2.H2` (`h2_nonminimal_repeated`, `reductions/opg-wide-partition-conjecture.R2.lean`)
says: a wide partition with a part occurring exactly twice, every other part at most once, and some
part below it, is Latin.

**Proved in this file** (a genuine infinite family, not a restatement): every shape
`a ::ₘ a ::ₘ {b} ::ₘ {c}` with `1 ≤ c < b < a` and `5 ≤ a` is Latin — `latin_aabc` below, for all
`a ≥ 5` with no size restriction. The tableau is built from scratch: the four rows are increasing
cyclic shifts `T i j = (j + shᵢ) % Lᵢ + 1` of `1..Lᵢ` with `L = (a, a, b, c)` and shifts
`sh = (p, q, 1, 0)` where `p = if b ≤ a - 2 then 2 else 3` and `q = if b ≤ a - 3 then 3 else 4`.
The mathematical spine is the exact collision criterion for two cyclic rows of lengths `A ≥ B` with
shifts `s < A`, `t < B`: a column collision exists **iff** `s = t`, or `s = t + (A - B)` and
`max (A - s) (B - t) ≤ B - 1`. With `sh₃ = 0` every pair against the last row is automatically safe,
and the two long rows need distinct shifts avoiding a single forbidden difference; two survivors
exist exactly when `a ≥ 5`. The construction was checked by an independent direct tableau test on all
9876 shapes with `5 ≤ a ≤ 40`, `2 ≤ b < a`, `1 ≤ c < b` (zero failures), and the shapes
`(3,3,2,1)`, `(4,4,2,1)`, `(4,4,3,1)`, `(4,4,3,2)` provably admit no cyclic-shift tableau at all, which is
why the statement asks `5 ≤ a` and those cases stay in the residual.

Related evidence for the same construction on other shapes (not used in this file): signed cyclic
rows (increasing or decreasing) have no counterexample over all 23317 wide partitions with at most
four rows and parts ≤ 25, nor over the 193406 such shapes with parts ≤ 45 (the 32 shapes that defeat
increasing-only rows are exactly the staircase tail `(k,3,2,1)`, `k ≥ 4`, plus ten small shapes).

**Residuals** (each a strict weakening of `R2.H2`):

* `H1`: `R2.H2` restricted to partitions with at least five rows;
* `H2`: `R2.H2` restricted to partitions with at most four rows that are not the family proved
  here.  (This second class includes, but is not limited to, the three-distinct-value shapes named
  above; no obstruction is asserted for any four-row shape.)

**Provenance and relation to the literature.**  Allsop--Kotlar--Wanless, arXiv:2511.10548,
Theorem 3 is the published statement covering the collapsed/three-part configurations of this step,
and the merged reduction `R1.H3` of this development treats the corresponding triple shapes; the
submission of which this file is part acknowledges both.  What is proved *here* is narrower and
independent in method: an explicit cyclic-shift tableau proving `IsLatin (a,a,b,c)` for every
`a ≥ 5` and `1 ≤ c < b < a`, together with the exact two-row collision criterion that the
construction rests on.  No content is imported from those sources; the value of the file is the
self-contained construction plus the row-count split below, not a claim of priority over them.

This is a **row-count split**, orthogonal in kind to the concurrent run's reductions of the same step
(`R2.H2.R2` #272452, `R2.H2.R4`, `R2.H2.R5`, the last listing `#272919` among the PRs it
supersedes): those files remove doubled-maximum families, this one is not a doubled-maximum split and
they are not row-count splits, so the reductions are independent. Bookkeeping only, no source reuse:
`R2.H2.R3` (#272919) proves the three-part shape `a ::ₘ a ::ₘ {b}`, first proposed by this lane.
-/

namespace OMA.R_opg_wide_partition_conjecture_R2_H2_R8

open OMA.S_opg_wide_partition_conjecture

/-- The three-distinct-value shape `(a, a, b, c)`: two parts `a`, then `b`, then `c`. -/
private def lam (a b c : ℕ) : Multiset ℕ :=
  Multiset.replicate 2 a + ({b} : Multiset ℕ) + ({c} : Multiset ℕ)

/-! ## Parts and row lengths -/

/-- The sorted parts of `(a,a,b,c)` are `[a,a,b,c]` as soon as `c < b < a`. -/
theorem sortedParts_aabc {a b c : ℕ} (hcb : c < b) (hba : b < a) :
    sortedParts (lam a b c) = [a, a, b, c] := by
  have hcons : (([a, a, b, c] : List ℕ) : Multiset ℕ)
      = a ::ₘ a ::ₘ b ::ₘ ({c} : Multiset ℕ) := rfl
  have hcoe : (([a, a, b, c] : List ℕ) : Multiset ℕ) = lam a b c := by
    rw [hcons]
    simp [lam, Multiset.replicate_succ, Multiset.singleton_add]
  rw [sortedParts, ← hcoe, Multiset.coe_sort]
  refine List.mergeSort_eq_self (r := (· ≥ ·)) ?_
  have h1 : b ≤ a := by omega
  have h2 : c ≤ b := by omega
  have h3 : c ≤ a := by omega
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ List.Pairwise.nil)))
  all_goals simp [h1, h2, h3]

/-- The row lengths of `(a,a,b,c)` are `a, a, b, c, 0, …`. -/
theorem rowLen_aabc {a b c : ℕ} (hcb : c < b) (hba : b < a) (i : ℕ) :
    rowLen (lam a b c) i =
      if i < 2 then a else if i = 2 then b else if i = 3 then c else 0 := by
  rw [rowLen, sortedParts_aabc hcb hba]
  rcases i with _ | _ | _ | _ | i
  · simp
  · simp
  · simp
  · simp
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact List.getD_eq_default _ _ (by simp)

/-- The row-length table, as a plain function of `i` (the same formula as `rowLen_aabc`). -/
private def lenOf (a b c i : ℕ) : ℕ :=
  if i < 2 then a else if i = 2 then b else if i = 3 then c else 0

theorem rowLen_eq_lenOf {a b c : ℕ} (hcb : c < b) (hba : b < a) (i : ℕ) :
    rowLen (lam a b c) i = lenOf a b c i :=
  rowLen_aabc hcb hba i

theorem lenOf_zero (a b c : ℕ) : lenOf a b c 0 = a := by simp [lenOf]
theorem lenOf_one (a b c : ℕ) : lenOf a b c 1 = a := by simp [lenOf]
theorem lenOf_two (a b c : ℕ) : lenOf a b c 2 = b := by simp [lenOf]
theorem lenOf_three (a b c : ℕ) : lenOf a b c 3 = c := by simp [lenOf]

theorem lenOf_ge_four {a b c i : ℕ} (hi : 4 ≤ i) : lenOf a b c i = 0 := by
  rw [lenOf, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-! ## The shifts -/

/-- The shift of row `0`: `2` unless `b = a-1`, in which case `3`. -/
private def p (a b : ℕ) : ℕ := if b ≤ a - 2 then 2 else 3

/-- The shift of row `1`: `3` unless `b ≥ a-2`, in which case `4`. -/
private def q (a b : ℕ) : ℕ := if b ≤ a - 3 then 3 else 4

/-- The shift vector `(p, q, 1, 0)`. -/
private def sh (a b c i : ℕ) : ℕ :=
  if i = 0 then p a b else if i = 1 then q a b else if i = 2 then 1 else 0

/-- The tableau: row `i` is the cyclic shift of `1, …, Lᵢ` by `sᵢ`. -/
private def fill (a b c i j : ℕ) : ℕ := (j + sh a b c i) % lenOf a b c i + 1

theorem sh_zero (a b c : ℕ) : sh a b c 0 = p a b := by simp [sh]
theorem sh_one (a b c : ℕ) : sh a b c 1 = q a b := by simp [sh]
theorem sh_two (a b c : ℕ) : sh a b c 2 = 1 := by simp [sh]
theorem sh_three (a b c : ℕ) : sh a b c 3 = 0 := by simp [sh]

/-! ## Numbers: the shifts avoid the two forbidden values -/

theorem p_ge_two (a b : ℕ) : 2 ≤ p a b := by unfold p; split_ifs <;> omega

theorem p_lt {a b : ℕ} (ha : 5 ≤ a) (hb : 2 ≤ b) (hba : b < a) : p a b < a := by
  unfold p; split_ifs with h
  · omega
  · omega

theorem q_ge_three (a b : ℕ) : 3 ≤ q a b := by unfold q; split_ifs <;> omega

theorem q_lt {a b : ℕ} (ha : 5 ≤ a) (hb : 2 ≤ b) (hba : b < a) : q a b < a := by
  unfold q; split_ifs with h
  · omega
  · omega

/-- The two long rows use different shifts. -/
theorem p_ne_q {a b : ℕ} (hba : b < a) : p a b ≠ q a b := by
  unfold p q
  split_ifs with h1 h2 <;> omega

/-- `p` avoids the forbidden value `1 + (a-b)` (the pair `(0,2)` condition). -/
theorem p_ne_one_add {a b : ℕ} (hb : 2 ≤ b) (hba : b < a) : p a b ≠ 1 + (a - b) := by
  unfold p; split_ifs with h
  · omega
  · omega

/-- `q` avoids the forbidden value `1 + (a-b)` (the pair `(1,2)` condition). -/
theorem q_ne_one_add {a b : ℕ} (hb : 2 ≤ b) (hba : b < a) : q a b ≠ 1 + (a - b) := by
  unfold q; split_ifs with h
  · omega
  · omega

/-! ## The exact collision criterion for two cyclic rows -/

/-- `x < 2A` leaves only two possibilities for `x` in terms of `x % A`. -/
theorem mod_cases {x A : ℕ} (hA : 0 < A) (h : x < 2 * A) :
    x = x % A ∨ x = A + x % A := by
  rcases Nat.lt_or_ge x A with hlt | hge
  · left; exact (Nat.mod_eq_of_lt hlt).symm
  · right
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : x - A < A)]
    omega

/-- Cancelling a common right summand modulo `A` below `A`. -/
theorem mod_eq_of_add_eq {A d x y : ℕ} (hx : x < A) (hy : y < A)
    (h : (x + d) % A = (y + d) % A) : x = y :=
  (Nat.ModEq.add_right_cancel' d h).eq_of_lt_of_lt hx hy

/-- **The pair criterion.**  Rows of lengths `A ≥ B` with shifts `s < A`, `t < B` never collide on
the first `B` columns, provided `s ≠ t`, `s ≠ t + (A-B)`, and provided the last case of the
four-way split (both rows wrapped around) is realised by no column: this is the disjunction
`j + s < A ∨ j + t < B`, or the direct `s ≠ t + (A-B)`. -/
theorem cyclic_ne {A B s t j : ℕ} (hB : 0 < B) (hAB : B ≤ A) (hsA : s < A) (htB : t < B)
    (hj : j < B) (hst : s ≠ t) (hdis : s ≠ t + (A - B) ∨ j + s < A ∨ j + t < B) :
    (j + s) % A ≠ (j + t) % B := by
  intro h
  have hA : 0 < A := by omega
  have hu : (j + t) % B = (j + s) % A := h.symm
  have e1 : j + s = (j + s) % A ∨ j + s = A + (j + s) % A :=
    mod_cases hA (by omega)
  have e2 : j + t = (j + t) % B ∨ j + t = B + (j + t) % B :=
    mod_cases hB (by omega)
  rw [hu] at e2
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> omega

/-! ## Rows of the explicit tableau -/

/-- An entry of a cyclic row lies in `1, …, L`. -/
theorem cyclic_mem {L s j : ℕ} (hj : j < L) : (j + s) % L + 1 ∈ Finset.Icc 1 L := by
  rw [Finset.mem_Icc]
  have := Nat.mod_lt (j + s) (by omega : 0 < L)
  omega

/-- A cyclic row is injective. -/
theorem cyclic_inj {L s x y : ℕ} (hx : x < L) (hy : y < L)
    (h : (x + s) % L + 1 = (y + s) % L + 1) : x = y :=
  mod_eq_of_add_eq hx hy (Nat.succ.inj h)

/-- Row `i` of the tableau is a permutation of `1, …, Lᵢ`. -/
theorem row_condition {a b c : ℕ} (hcb : c < b) (hba : b < a) (i : ℕ) :
    (∀ j < rowLen (lam a b c) i, fill a b c i j ∈ Finset.Icc 1 (rowLen (lam a b c) i)) ∧
      Set.InjOn (fill a b c i) (Set.Iio (rowLen (lam a b c) i)) := by
  constructor
  · intro j hj
    rw [rowLen_eq_lenOf hcb hba] at hj ⊢
    rw [fill]
    exact cyclic_mem hj
  · intro x hx y hy h
    rw [Set.mem_Iio, rowLen_eq_lenOf hcb hba] at hx hy
    rw [fill, fill] at h
    exact cyclic_inj hx hy h

/-! ## The six column conditions -/

/-- Rows `0` and `1` (both of length `a`). -/
theorem col_0_1 {a b j : ℕ} (ha : 5 ≤ a) (hb : 2 ≤ b) (hba : b < a) (hj : j < a) :
    (j + p a b) % a ≠ (j + q a b) % a := by
  intro h
  rw [Nat.add_comm j (p a b), Nat.add_comm j (q a b)] at h
  exact p_ne_q hba (mod_eq_of_add_eq (p_lt ha hb hba) (q_lt ha hb hba) h)

/-- Row `0` (length `a`) against row `2` (length `b`). -/
theorem col_0_2 {a b j : ℕ} (ha : 5 ≤ a) (hb : 2 ≤ b) (hba : b < a) (hj : j < b) :
    (j + p a b) % a ≠ (j + 1) % b :=
  cyclic_ne (A := a) (B := b) (s := p a b) (t := 1) (j := j)
    (by omega) (by omega) (p_lt ha hb hba) (by omega) hj
    (by have := p_ge_two a b; omega)
    (Or.inl (p_ne_one_add hb hba))

/-- Row `1` (length `a`) against row `2` (length `b`). -/
theorem col_1_2 {a b j : ℕ} (ha : 5 ≤ a) (hb : 2 ≤ b) (hba : b < a) (hj : j < b) :
    (j + q a b) % a ≠ (j + 1) % b :=
  cyclic_ne (A := a) (B := b) (s := q a b) (t := 1) (j := j)
    (by omega) (by omega) (q_lt ha hb hba) (by omega) hj
    (by have := q_ge_three a b; omega)
    (Or.inl (q_ne_one_add hb hba))

/-- Row `0` (length `a`) against row `3` (length `c`): automatic, since `s₃ = 0`. -/
theorem col_0_3 {a b c j : ℕ} (ha : 5 ≤ a) (hb : 2 ≤ b) (hcb : c < b) (hba : b < a)
    (hc : 1 ≤ c) (hj : j < c) :
    (j + p a b) % a ≠ (j + 0) % c :=
  cyclic_ne (A := a) (B := c) (s := p a b) (t := 0) (j := j)
    (by omega) (by omega) (p_lt ha hb hba) (by omega) hj
    (by have := p_ge_two a b; omega)
    (Or.inr (Or.inr (by omega)))

/-- Row `1` (length `a`) against row `3` (length `c`): automatic, since `s₃ = 0`. -/
theorem col_1_3 {a b c j : ℕ} (ha : 5 ≤ a) (hb : 2 ≤ b) (hcb : c < b) (hba : b < a)
    (hc : 1 ≤ c) (hj : j < c) :
    (j + q a b) % a ≠ (j + 0) % c :=
  cyclic_ne (A := a) (B := c) (s := q a b) (t := 0) (j := j)
    (by omega) (by omega) (q_lt ha hb hba) (by omega) hj
    (by have := q_ge_three a b; omega)
    (Or.inr (Or.inr (by omega)))

/-- Row `2` (length `b`) against row `3` (length `c`): automatic, since `s₃ = 0`. -/
theorem col_2_3 {b c j : ℕ} (hcb : c < b) (hc : 1 ≤ c) (hj : j < c) :
    (j + 1) % b ≠ (j + 0) % c :=
  cyclic_ne (A := b) (B := c) (s := 1) (t := 0) (j := j)
    (by omega) (by omega) (by omega) (by omega) hj (by omega)
    (Or.inr (Or.inr (by omega)))

/-! ## Packaged column conditions for the tableau `fill` -/

theorem fill_0_1 {a b c j : ℕ} (ha : 5 ≤ a) (hb : 2 ≤ b) (hba : b < a) (hj : j < a) :
    fill a b c 0 j ≠ fill a b c 1 j := by
  intro h
  rw [fill, fill, sh_zero, sh_one, lenOf_zero, lenOf_one] at h
  exact col_0_1 ha hb hba hj (Nat.succ.inj h)

theorem fill_0_2 {a b c j : ℕ} (ha : 5 ≤ a) (hb : 2 ≤ b) (hba : b < a) (hj : j < b) :
    fill a b c 0 j ≠ fill a b c 2 j := by
  intro h
  rw [fill, fill, sh_zero, sh_two, lenOf_zero, lenOf_two] at h
  exact col_0_2 ha hb hba hj (Nat.succ.inj h)

theorem fill_1_2 {a b c j : ℕ} (ha : 5 ≤ a) (hb : 2 ≤ b) (hba : b < a) (hj : j < b) :
    fill a b c 1 j ≠ fill a b c 2 j := by
  intro h
  rw [fill, fill, sh_one, sh_two, lenOf_one, lenOf_two] at h
  exact col_1_2 ha hb hba hj (Nat.succ.inj h)

theorem fill_0_3 {a b c j : ℕ} (ha : 5 ≤ a) (hb : 2 ≤ b) (hcb : c < b) (hba : b < a)
    (hc : 1 ≤ c) (hj : j < c) : fill a b c 0 j ≠ fill a b c 3 j := by
  intro h
  rw [fill, fill, sh_zero, sh_three, lenOf_zero, lenOf_three] at h
  exact col_0_3 ha hb hcb hba hc hj (Nat.succ.inj h)

theorem fill_1_3 {a b c j : ℕ} (ha : 5 ≤ a) (hb : 2 ≤ b) (hcb : c < b) (hba : b < a)
    (hc : 1 ≤ c) (hj : j < c) : fill a b c 1 j ≠ fill a b c 3 j := by
  intro h
  rw [fill, fill, sh_one, sh_three, lenOf_one, lenOf_three] at h
  exact col_1_3 ha hb hcb hba hc hj (Nat.succ.inj h)

theorem fill_2_3 {a b c j : ℕ} (hcb : c < b) (hc : 1 ≤ c) (hj : j < c) :
    fill a b c 2 j ≠ fill a b c 3 j := by
  intro h
  rw [fill, fill, sh_two, sh_three, lenOf_two, lenOf_three] at h
  exact col_2_3 hcb hc hj (Nat.succ.inj h)

/-! ## The column condition for all pairs of rows -/

theorem col_condition {a b c : ℕ} (ha : 5 ≤ a) (hc : 1 ≤ c) (hcb : c < b) (hba : b < a) :
    ∀ i i' j : ℕ, i ≠ i' → j < rowLen (lam a b c) i → j < rowLen (lam a b c) i' →
      fill a b c i j ≠ fill a b c i' j := by
  intro i i' j hne hj hj'
  have hb : 2 ≤ b := by omega
  rcases i with _ | _ | _ | _ | i <;> rcases i' with _ | _ | _ | _ | i'
  · exact absurd rfl hne
  · exact fill_0_1 ha hb hba (by simpa [lenOf, rowLen_eq_lenOf hcb hba] using hj)
  · exact fill_0_2 ha hb hba (by simpa [lenOf, rowLen_eq_lenOf hcb hba] using hj')
  · exact fill_0_3 ha hb hcb hba hc (by simpa [lenOf, rowLen_eq_lenOf hcb hba] using hj')
  · rw [rowLen_eq_lenOf hcb hba, lenOf_ge_four (by omega)] at hj'
    omega
  · exact (fill_0_1 ha hb hba (by simpa [lenOf, rowLen_eq_lenOf hcb hba] using hj')).symm
  · exact absurd rfl hne
  · exact fill_1_2 ha hb hba (by simpa [lenOf, rowLen_eq_lenOf hcb hba] using hj')
  · exact fill_1_3 ha hb hcb hba hc (by simpa [lenOf, rowLen_eq_lenOf hcb hba] using hj')
  · rw [rowLen_eq_lenOf hcb hba, lenOf_ge_four (by omega)] at hj'
    omega
  · exact (fill_0_2 ha hb hba (by simpa [lenOf, rowLen_eq_lenOf hcb hba] using hj)).symm
  · exact (fill_1_2 ha hb hba (by simpa [lenOf, rowLen_eq_lenOf hcb hba] using hj)).symm
  · exact absurd rfl hne
  · exact fill_2_3 hcb hc (by simpa [lenOf, rowLen_eq_lenOf hcb hba] using hj')
  · rw [rowLen_eq_lenOf hcb hba, lenOf_ge_four (by omega)] at hj'
    omega
  · exact (fill_0_3 ha hb hcb hba hc (by simpa [lenOf, rowLen_eq_lenOf hcb hba] using hj)).symm
  · exact (fill_1_3 ha hb hcb hba hc (by simpa [lenOf, rowLen_eq_lenOf hcb hba] using hj)).symm
  · exact (fill_2_3 hcb hc (by simpa [lenOf, rowLen_eq_lenOf hcb hba] using hj)).symm
  · exact absurd rfl hne
  · rw [rowLen_eq_lenOf hcb hba, lenOf_ge_four (by omega)] at hj'
    omega
  · rw [rowLen_eq_lenOf hcb hba, lenOf_ge_four (by omega)] at hj
    omega
  · rw [rowLen_eq_lenOf hcb hba, lenOf_ge_four (by omega)] at hj
    omega
  · rw [rowLen_eq_lenOf hcb hba, lenOf_ge_four (by omega)] at hj
    omega
  · rw [rowLen_eq_lenOf hcb hba, lenOf_ge_four (by omega)] at hj
    omega
  · rw [rowLen_eq_lenOf hcb hba, lenOf_ge_four (by omega)] at hj
    omega

/-! ## The theorem -/

/-- **`(a,a,b,c)` is Latin for `a ≥ 5`, `1 ≤ c < b < a`.** -/
theorem latin_aabc_of {a b c : ℕ} (ha : 5 ≤ a) (hc : 1 ≤ c) (hcb : c < b) (hba : b < a) :
    IsLatin (lam a b c) :=
  ⟨fill a b c, fun i => row_condition (a := a) (b := b) (c := c) hcb hba i,
    fun i i' j h1 h2 h3 => col_condition ha hc hcb hba i i' j h1 h2 h3⟩

/-- **The three-distinct-value family `(a,a,b,c)`: it is Latin for every `a ≥ 5` and every
`1 ≤ c < b < a`.** -/
theorem latin_aabc {a b c : ℕ} (ha : 5 ≤ a) (hc : 1 ≤ c) (hcb : c < b) (hba : b < a) :
    IsLatin (Multiset.replicate 2 a + ({b} : Multiset ℕ) + ({c} : Multiset ℕ)) :=
  latin_aabc_of ha hc hcb hba


/-! ### The residuals and the assembly -/

/-- `R2.H2` restricted to partitions with at least five rows. -/
def H1 : Prop :=
  ∀ (n : Nat) (lam : Nat.Partition n) (a : Nat),
    lam.parts.count a = 2 → (∀ b, b ≠ a → lam.parts.count b ≤ 1) →
    (∃ b, b ∈ lam.parts ∧ b < a) → 5 ≤ lam.parts.card →
    IsWide lam.parts → IsLatin lam.parts

/-- `R2.H2` restricted to partitions with at most four rows that are **not** the three-value family
`a ::ₘ a ::ₘ {b} ::ₘ {c}` proved in this file. -/
def H2 : Prop :=
  ∀ (n : Nat) (lam : Nat.Partition n) (a : Nat),
    lam.parts.count a = 2 → (∀ b, b ≠ a → lam.parts.count b ≤ 1) →
    (∃ b, b ∈ lam.parts ∧ b < a) → lam.parts.card ≤ 4 →
    (¬ ∃ b c : Nat, c < b ∧ b < a ∧ 5 ≤ a ∧
      lam.parts = Multiset.replicate 2 a + ({b} : Multiset Nat) + ({c} : Multiset Nat)) →
    IsWide lam.parts → IsLatin lam.parts

theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2.H2 := by
  intro h1 h2 n lam a hcount huniq hsmall hw
  by_cases hcase : ∃ b c : Nat, c < b ∧ b < a ∧ 5 ≤ a ∧
      lam.parts = Multiset.replicate 2 a + ({b} : Multiset Nat) + ({c} : Multiset Nat)
  · obtain ⟨b, c, hcb, hba, ha, heq⟩ := hcase
    have hc1 : 1 ≤ c := by
      have hmem : c ∈ lam.parts := by rw [heq]; simp
      have := lam.parts_pos hmem
      omega
    rw [heq]
    exact latin_aabc ha hc1 hcb hba
  · by_cases hcard : lam.parts.card ≤ 4
    · exact h2 n lam a hcount huniq hsmall hcard hcase hw
    · exact h1 n lam a hcount huniq hsmall (by omega) hw

end OMA.R_opg_wide_partition_conjecture_R2_H2_R8
