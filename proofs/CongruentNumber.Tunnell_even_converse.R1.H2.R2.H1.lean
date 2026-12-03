/-
# Proof of `CongruentNumber.Tunnell_even_converse.R1.H2.R2.H1`

For every prime `p` with `p % 8 = 5`,

  `(2 * |C(2p)| - |D(2p)|) % 8 = 4`,

where `C n = {(x,y,z) in Z^3 : n = 8x^2 + 2y^2 + 64z^2}` and
`D n = {(x,y,z) in Z^3 : n = 8x^2 + 2y^2 + 16z^2}`.  This is the exact mod-8 count
congruence (not the non-congruence of `2p`): it shows Tunnell's even criterion fails on the
family `n = 2p`, `p % 8 = 5`.

The argument is elementary: divide the two equations by 2, observe that `x` and `y` are odd,
and split off the `z = 0` fibre.  On `z != 0` the three sign flips act freely, so the count
there is divisible by 8; the `z = 0` fibre is 4 copies of the positive solutions of
`4x^2 + y^2 = p`, and there is exactly one such positive solution (Fermat's two-square
theorem plus uniqueness of the two-square representation of a prime).  Hence both counts are
`4 mod 8` and `2|C(2p)| - |D(2p)| = 4 mod 8`.

Provenance and novelty.  Tunnell (Invent. Math. 72 (1983) 323-334), p.325, defines
`b(n) = |C(2n)| - |D(2n)|/2`, so the statement proved here is exactly `2*b(p) == 4 (mod 8)`,
i.e. `b(p) == 2 (mod 4)`.  Tunnell's Table 1 (p.331) lists the NUMERICAL VALUES of `b(p)` for
the 24 primes `p % 8 = 5`, `p < 500`, and his Proposition 7 (p.332, via class numbers and
Pizer's theorem) proves only the TWO-prime analogue `b(p*q) == 4 (mod 8)`.  Tunnell cites the
classical non-congruence of `2p` for `p % 8 = 5` to Alter-Curtz-Kubota (1972), Dickson and
Razar (1974); none of those references states or proves this exact integer count congruence
for a single prime, and a literature search found no published proof of `b(p) == 2 (mod 4)`
for all `p % 8 = 5`.  The proof below is therefore new: it uses only residues modulo 8, free
sign actions on the finite counts, and uniqueness of the two-square representation of a prime
(no class numbers, no modular forms, no BSD).
-/
import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1_H2_R2
import Mathlib


/-!
# Proof of step `CongruentNumber.Tunnell_even_converse.R1.H2.R2.H1`

Target (step H1, namespace `OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R2`):

`∀ p : ℕ, p.Prime → p % 8 = 5 → (2 * ((CongruentNumber.C (2*p)).ncard : ℤ)
   - (CongruentNumber.D (2*p)).ncard) % 8 = 4`

with (`FormalConjectures/Wikipedia/CongruentNumber.lean`)
`C n = {(x,y,z) : ℤ×ℤ×ℤ | n = 8*x^2 + 2*y^2 + 64*z^2}`,
`D n = {(x,y,z) : ℤ×ℤ×ℤ | n = 8*x^2 +  2*y^2 + 16*z^2}`.

The proof is organised through the following steps:

* S1  `C n` and `D n` are **finite** for every `n` (bounded coordinates:
      `8x^2 ≤ n`, `2y^2 ≤ n`, `64z^2 ≤ n`, `16z^2 ≤ n`), so `Set.ncard` is the honest count.
* S2  for `n = 2p` both equations **divide by 2**:
      `C (2p) = Quad 32 p`, `D (2p) = Quad 8 p` with
      `Quad c p = {(x,y,z) | p = 4x^2 + y^2 + c*z^2}`  (`c = 32` for `C`, `c = 8` for `D`),
      and `Quad c p` is finite too.
* S3  the **sign symmetries** `x ↦ -x`, `y ↦ -y`, `z ↦ -z` preserve `Quad` and `Fib`, with
      `Fib c p (-z) = Fib c p z`, where `Fib c p z = {(x,y) | p = 4x^2 + y^2 + c*z^2}`
      is the `z`-fibre; this is the mechanism behind the multiplicity factorisations.
      The `z`-fibre decomposition of `Quad` is `Quad_eq_iUnion_fib`.
* S4  the **parity/residue input**: for `p % 8 = 5` and `8 ∣ c`, every element of `Fib c p z`
      has `x ≠ 0` and `y ≠ 0` (proof: in `ZMod 8`, `4x^2 + y^2 ≡ 5` forces `x,y ≠ 0`).
      Combined with the 4 sign combinations this gives the `4 ∣ |Fib|` divisibility used in
      the lead's argument; that divisibility is **proved** in S5 (`Fib_card_dvd_four`).
* S5  `4 ∣ (Fib c p z).ncard` for `p % 8 = 5`, `8 ∣ c` (`Fib_card_dvd_four`), via the two
      free sign involutions `x ↦ -x`, `y ↦ -y` (`ncard_eq_two_mul_of_fst_flip`,
      `ncard_eq_two_mul_of_snd_flip`).
-/

namespace OMA.TunnellA

open CongruentNumber

/- ## S1 Finiteness of `C n` and `D n` -/

/-- The diagonal ternary quadratic level set `n = a x^2 + b y^2 + c z^2` over `ℤ³`. -/
def Diag (a b c n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {v | (n : ℤ) = a * v.1 ^ 2 + b * v.2.1 ^ 2 + c * v.2.2 ^ 2}

lemma mem_Diag {a b c n : ℕ} {v : ℤ × ℤ × ℤ} :
    v ∈ Diag a b c n ↔ (n : ℤ) = a * v.1 ^ 2 + b * v.2.1 ^ 2 + c * v.2.2 ^ 2 := Iff.rfl

/-- `C n` as a `Diag`. -/
lemma C_eq_Diag (n : ℕ) : CongruentNumber.C n = Diag 8 2 64 n := rfl

/-- `D n` as a `Diag`. -/
lemma D_eq_Diag (n : ℕ) : CongruentNumber.D n = Diag 8 2 16 n := rfl

/-- A single coordinate of a solution `n = a x^2 + b y^2 + c z^2` (`a ≥ 1`) is bounded by `n`:
`x^2 ≤ n`. -/
lemma sq_le_of_eq {a b c : ℕ} {n : ℕ} {x y z : ℤ} (ha : 1 ≤ a)
    (h : (n : ℤ) = a * x ^ 2 + b * y ^ 2 + c * z ^ 2) : x ^ 2 ≤ (n : ℤ) := by
  have hb : (0 : ℤ) ≤ b * y ^ 2 := by positivity
  have hc : (0 : ℤ) ≤ c * z ^ 2 := by positivity
  have h1 : x ^ 2 ≤ (a : ℤ) * x ^ 2 := by
    have ha' : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    nlinarith [sq_nonneg x]
  nlinarith [h, h1, hb, hc]

/-- From `x^2 ≤ n` (`x : ℤ`, `n : ℕ`) deduce `-n ≤ x ∧ x ≤ n`. -/
lemma abs_le_of_sq_le {x : ℤ} {n : ℕ} (h : x ^ 2 ≤ (n : ℤ)) :
    -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) := by
  have hn : (0 : ℤ) ≤ (n : ℤ) := by positivity
  have hn2 : (n : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
  have h2 : x ^ 2 ≤ (n : ℤ) ^ 2 := le_trans h hn2
  exact abs_le.mp (abs_le_of_sq_le_sq h2 hn)

/-- **Finiteness** of a diagonal ternary level set with positive coefficients. -/
theorem Diag_finite (a b c n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (Diag a b c n).Finite := by
  have hsub : Diag a b c n ⊆
      ↑((Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ
        ((Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Finset.Icc (-(n : ℤ)) (n : ℤ)))) := by
    rintro ⟨x, y, z⟩ hv
    rw [mem_Diag] at hv
    have h0a : (0 : ℤ) ≤ a * x ^ 2 := by positivity
    have h0b : (0 : ℤ) ≤ b * y ^ 2 := by positivity
    have h0c : (0 : ℤ) ≤ c * z ^ 2 := by positivity
    have hxx : x ^ 2 ≤ (n : ℤ) := sq_le_of_eq ha hv
    have hxy : y ^ 2 ≤ (n : ℤ) := by nlinarith [hv, h0a, h0c]
    have hzz : z ^ 2 ≤ (n : ℤ) := by nlinarith [hv, h0a, h0b]
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
    exact ⟨abs_le_of_sq_le hxx, abs_le_of_sq_le hxy, abs_le_of_sq_le hzz⟩
  exact Set.Finite.subset (Finset.finite_toSet _) hsub

/-- `C n` is finite for every `n` (hence `(C n).ncard` is the cardinality of a finite set). -/
theorem C_finite (n : ℕ) : (CongruentNumber.C n).Finite := by
  rw [C_eq_Diag]
  exact Diag_finite 8 2 64 n (by norm_num) (by norm_num) (by norm_num)

/-- `D n` is finite for every `n`. -/
theorem D_finite (n : ℕ) : (CongruentNumber.D n).Finite := by
  rw [D_eq_Diag]
  exact Diag_finite 8 2 16 n (by norm_num) (by norm_num) (by norm_num)

/- ## S2 Dividing the equations by 2 for `n = 2p` -/

/-- `Quad c p = {(x,y,z) : ℤ³ | p = 4x^2 + y^2 + c z^2}`: the level set of `C (2p)` for `c = 32`
and of `D (2p)` for `c = 8`. -/
def Quad (c : ℕ) (p : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {v | (p : ℤ) = 4 * v.1 ^ 2 + v.2.1 ^ 2 + c * v.2.2 ^ 2}

lemma mem_Quad {c p : ℕ} {v : ℤ × ℤ × ℤ} :
    v ∈ Quad c p ↔ (p : ℤ) = 4 * v.1 ^ 2 + v.2.1 ^ 2 + c * v.2.2 ^ 2 := Iff.rfl

/-- **`C (2p)` is the `c = 32` quadric**: dividing `2p = 8x² + 2y² + 64z²` by `2`. -/
lemma C_even (p : ℕ) : CongruentNumber.C (2 * p) = Quad 32 p := by
  ext v
  simp only [CongruentNumber.C, Quad, Set.mem_ofPred_eq]
  constructor <;> intro h <;> push_cast at h ⊢ <;> linarith [h]

/-- **`D (2p)` is the `c = 8` quadric**: dividing `2p = 8x² + 2y² + 16z²` by `2`. -/
lemma D_even (p : ℕ) : CongruentNumber.D (2 * p) = Quad 8 p := by
  ext v
  simp only [CongruentNumber.D, Quad, Set.mem_ofPred_eq]
  constructor <;> intro h <;> push_cast at h ⊢ <;> linarith [h]

/-- `Quad c p` is finite for `c ≥ 1` (so the divided counts are honest `ncard`s). -/
theorem Quad_finite (c p : ℕ) (hc : 1 ≤ c) : (Quad c p).Finite := by
  have hsub : Quad c p ⊆ Diag 4 1 c p := by
    rintro ⟨x, y, z⟩ hv
    rw [mem_Quad] at hv
    rw [mem_Diag]
    show (p : ℤ) = 4 * x ^ 2 + 1 * y ^ 2 + c * z ^ 2
    rw [hv]; ring
  exact Set.Finite.subset (Diag_finite 4 1 c p (by norm_num) (by norm_num) hc) hsub

/- ## S3 The `z`-fibres and the sign symmetries -/

/-- The `z`-fibre of `Quad c p`: the `(x,y)` solving `p = 4x^2 + y^2 + c z^2`. -/
def Fib (c : ℕ) (p : ℕ) (z : ℤ) : Set (ℤ × ℤ) :=
  {u | (p : ℤ) = 4 * u.1 ^ 2 + u.2 ^ 2 + c * z ^ 2}

lemma mem_Fib {c p : ℕ} {z : ℤ} {u : ℤ × ℤ} :
    u ∈ Fib c p z ↔ (p : ℤ) = 4 * u.1 ^ 2 + u.2 ^ 2 + c * z ^ 2 := Iff.rfl

/-- `Fib c p z` is finite. -/
theorem Fib_finite (c p : ℕ) (z : ℤ) : (Fib c p z).Finite := by
  have hsub : Fib c p z ⊆
      ↑((Finset.Icc (-(p : ℤ)) (p : ℤ)) ×ˢ (Finset.Icc (-(p : ℤ)) (p : ℤ))) := by
    rintro ⟨x, y⟩ hu
    rw [mem_Fib] at hu
    have h0 : (0 : ℤ) ≤ c * z ^ 2 := by positivity
    have hx : x ^ 2 ≤ (p : ℤ) := by nlinarith [hu, h0, sq_nonneg x]
    have hy : y ^ 2 ≤ (p : ℤ) := by nlinarith [hu, h0, sq_nonneg x]
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
    exact ⟨abs_le_of_sq_le hx, abs_le_of_sq_le hy⟩
  exact Set.Finite.subset (Finset.finite_toSet _) hsub

/-- Sign flip in `x` preserves the fibre. -/
lemma Fib_neg_fst {c p : ℕ} {z : ℤ} {u : ℤ × ℤ} :
    (-u.1, u.2) ∈ Fib c p z ↔ u ∈ Fib c p z := by
  have h : 4 * (-u.1) ^ 2 = 4 * u.1 ^ 2 := by ring
  rw [mem_Fib, mem_Fib, h]

/-- Sign flip in `y` preserves the fibre. -/
lemma Fib_neg_snd {c p : ℕ} {z : ℤ} {u : ℤ × ℤ} :
    (u.1, -u.2) ∈ Fib c p z ↔ u ∈ Fib c p z := by
  have h : (-u.2) ^ 2 = u.2 ^ 2 := by ring
  rw [mem_Fib, mem_Fib, h]

/-- **`z` and `-z` give the same fibre** (the `z ↦ -z` symmetry of `Quad`). -/
lemma Fib_neg_z {c p : ℕ} {z : ℤ} {u : ℤ × ℤ} :
    u ∈ Fib c p (-z) ↔ u ∈ Fib c p z := by
  have h : c * (-z) ^ 2 = c * z ^ 2 := by ring
  rw [mem_Fib, mem_Fib, h]

/-- Sign flip in `z` preserves `Quad c p`. -/
lemma Quad_neg_z {c p : ℕ} {v : ℤ × ℤ × ℤ} :
    (v.1, v.2.1, -v.2.2) ∈ Quad c p ↔ v ∈ Quad c p := by
  have h : c * (-v.2.2) ^ 2 = c * v.2.2 ^ 2 := by ring
  rw [mem_Quad, mem_Quad, h]

/-- Sign flip in `x` preserves `Quad c p`. -/
lemma Quad_neg_fst {c p : ℕ} {v : ℤ × ℤ × ℤ} :
    (-v.1, v.2.1, v.2.2) ∈ Quad c p ↔ v ∈ Quad c p := by
  have h : 4 * (-v.1) ^ 2 = 4 * v.1 ^ 2 := by ring
  rw [mem_Quad, mem_Quad, h]

/-- Sign flip in `y` preserves `Quad c p`. -/
lemma Quad_neg_snd {c p : ℕ} {v : ℤ × ℤ × ℤ} :
    (v.1, -v.2.1, v.2.2) ∈ Quad c p ↔ v ∈ Quad c p := by
  have h : (-v.2.1) ^ 2 = v.2.1 ^ 2 := by ring
  rw [mem_Quad, mem_Quad, h]

/-- `Quad c p` is the union of its `z`-fibres (`A = Σ_z N_c(z)` at the level of sets). -/
lemma Quad_eq_iUnion_fib (c p : ℕ) :
    Quad c p = ⋃ z : ℤ, {v : ℤ × ℤ × ℤ | v.2.2 = z ∧ (v.1, v.2.1) ∈ Fib c p z} := by
  ext v
  constructor
  · intro hv
    exact Set.mem_iUnion.2 ⟨v.2.2, rfl, hv⟩
  · intro hv
    obtain ⟨z, hz, hfib⟩ := Set.mem_iUnion.1 hv
    rw [← hz] at hfib
    exact hfib

/- ## S4 The residue input: for `p % 8 = 5` both `x` and `y` are nonzero -/

/-- Squares modulo `8` are never `5`. -/
lemma zmod8_sq_ne_five (t : ZMod 8) : t ^ 2 ≠ 5 := by revert t; decide

/-- `4 t^2` modulo `8` is never `5`. -/
lemma zmod8_four_sq_ne_five (t : ZMod 8) : 4 * t ^ 2 ≠ 5 := by revert t; decide

/-- **Parity lemma.** For `p % 8 = 5` and `8 ∣ c`, each element of the `z`-fibre has `x ≠ 0`
and `y ≠ 0` (in fact `x` and `y` are odd: `4x^2 + y^2 ≡ 5 (mod 8)` forces `y^2 ≡ 1` and
`4x^2 ≡ 4`). This is what makes the sign action free, hence fibre cardinalities are divisible
by `4`. -/
theorem Fib_ne_zero {c p : ℕ} (hc : 8 ∣ c) (hp : p % 8 = 5) {z : ℤ} {u : ℤ × ℤ}
    (hu : u ∈ Fib c p z) : u.1 ≠ 0 ∧ u.2 ≠ 0 := by
  have hp8 : ((p : ZMod 8)) = ((5 : ℕ) : ZMod 8) := by
    rw [ZMod.natCast_eq_natCast_iff' p 5 8, hp]
  have hc8 : ((c : ZMod 8)) = 0 := by
    have h : ((c : ℤ) : ZMod 8) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hc
    simpa using h
  have heq : ((p : ZMod 8)) = 4 * ((u.1 : ℤ) : ZMod 8) ^ 2 + ((u.2 : ℤ) : ZMod 8) ^ 2
      + ((c : ZMod 8)) * ((z : ℤ) : ZMod 8) ^ 2 := by
    have h := congrArg (fun t : ℤ => (t : ZMod 8)) hu
    push_cast at h
    exact h
  rw [hc8, zero_mul, add_zero] at heq
  constructor
  · intro h0
    have h := heq
    rw [h0, hp8] at h
    simp at h
    exact zmod8_sq_ne_five _ h.symm
  · intro h0
    have h := heq
    rw [h0, hp8] at h
    simp at h
    exact zmod8_four_sq_ne_five _ h.symm


/- ## S5 `4 ∣ |Fib|`: the free sign action of `(ℤ/2)²` on a zero-free fibre -/

/-- A finite set of integer pairs invariant under `x ↦ -x` with no point of `x = 0` has exactly
twice as many points in the right half-plane: the flip is a fixed-point-free involution and
exactly one point of each pair is in the half-plane. -/
lemma ncard_eq_two_mul_of_fst_flip {s : Set (ℤ × ℤ)} (hs : s.Finite)
    (h : ∀ u ∈ s, (-u.1, u.2) ∈ s) (hne : ∀ u ∈ s, u.1 ≠ 0) :
    s.ncard = 2 * ({u ∈ s | 0 < u.1} : Set (ℤ × ℤ)).ncard := by
  have ht : ({u ∈ s | 0 < u.1} : Set (ℤ × ℤ)).Finite := hs.subset (fun u hu => hu.1)
  have hn : ({u ∈ s | u.1 < 0} : Set (ℤ × ℤ)).Finite := hs.subset (fun u hu => hu.1)
  have heq : ({u ∈ s | u.1 < 0} : Set (ℤ × ℤ)).ncard
      = ({u ∈ s | 0 < u.1} : Set (ℤ × ℤ)).ncard := by
    refine Set.ncard_congr' ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨⟨x, y⟩, ⟨hu, hx⟩⟩
      exact ⟨(-x, y), ⟨h (x, y) hu, by simpa using hx⟩⟩
    · rintro ⟨⟨x, y⟩, ⟨hu, hx⟩⟩
      exact ⟨(-x, y), ⟨h (x, y) hu, by simpa using hx⟩⟩
    · rintro ⟨⟨x, y⟩, ⟨hu, hx⟩⟩
      exact Subtype.ext (by simp)
    · rintro ⟨⟨x, y⟩, ⟨hu, hx⟩⟩
      exact Subtype.ext (by simp)
  have hdisj : Disjoint ({u ∈ s | 0 < u.1} : Set (ℤ × ℤ)) {u ∈ s | u.1 < 0} := by
    rw [Set.disjoint_left]
    rintro u ⟨_, h1⟩ ⟨_, h2⟩
    linarith
  have hunion : s = ({u ∈ s | 0 < u.1} : Set (ℤ × ℤ)) ∪ {u ∈ s | u.1 < 0} := by
    ext u
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hu
      rcases lt_or_gt_of_ne (hne u hu) with hlt | hgt
      · exact Or.inr ⟨hu, hlt⟩
      · exact Or.inl ⟨hu, hgt⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  have hstep : s.ncard = ({u ∈ s | 0 < u.1} : Set (ℤ × ℤ)).ncard
      + ({u ∈ s | u.1 < 0} : Set (ℤ × ℤ)).ncard := by
    conv_lhs => rw [hunion]
    rw [Set.ncard_union_eq hdisj ht hn]
  rw [hstep, heq]
  ring

/-- The same for the flip `y ↦ -y`. -/
lemma ncard_eq_two_mul_of_snd_flip {s : Set (ℤ × ℤ)} (hs : s.Finite)
    (h : ∀ u ∈ s, (u.1, -u.2) ∈ s) (hne : ∀ u ∈ s, u.2 ≠ 0) :
    s.ncard = 2 * ({u ∈ s | 0 < u.2} : Set (ℤ × ℤ)).ncard := by
  have ht : ({u ∈ s | 0 < u.2} : Set (ℤ × ℤ)).Finite := hs.subset (fun u hu => hu.1)
  have hn : ({u ∈ s | u.2 < 0} : Set (ℤ × ℤ)).Finite := hs.subset (fun u hu => hu.1)
  have heq : ({u ∈ s | u.2 < 0} : Set (ℤ × ℤ)).ncard
      = ({u ∈ s | 0 < u.2} : Set (ℤ × ℤ)).ncard := by
    refine Set.ncard_congr' ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨⟨x, y⟩, ⟨hu, hx⟩⟩
      exact ⟨(x, -y), ⟨h (x, y) hu, by simpa using hx⟩⟩
    · rintro ⟨⟨x, y⟩, ⟨hu, hx⟩⟩
      exact ⟨(x, -y), ⟨h (x, y) hu, by simpa using hx⟩⟩
    · rintro ⟨⟨x, y⟩, ⟨hu, hx⟩⟩
      exact Subtype.ext (by simp)
    · rintro ⟨⟨x, y⟩, ⟨hu, hx⟩⟩
      exact Subtype.ext (by simp)
  have hdisj : Disjoint ({u ∈ s | 0 < u.2} : Set (ℤ × ℤ)) {u ∈ s | u.2 < 0} := by
    rw [Set.disjoint_left]
    rintro u ⟨_, h1⟩ ⟨_, h2⟩
    linarith
  have hunion : s = ({u ∈ s | 0 < u.2} : Set (ℤ × ℤ)) ∪ {u ∈ s | u.2 < 0} := by
    ext u
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hu
      rcases lt_or_gt_of_ne (hne u hu) with hlt | hgt
      · exact Or.inr ⟨hu, hlt⟩
      · exact Or.inl ⟨hu, hgt⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  have hstep : s.ncard = ({u ∈ s | 0 < u.2} : Set (ℤ × ℤ)).ncard
      + ({u ∈ s | u.2 < 0} : Set (ℤ × ℤ)).ncard := by
    conv_lhs => rw [hunion]
    rw [Set.ncard_union_eq hdisj ht hn]
  rw [hstep, heq]
  ring

/-- **`4 ∣ |Fib c p z|`** for `p % 8 = 5`, `8 ∣ c`: apply the two sign flips (`x` then `y`);
`Fib_ne_zero` makes both actions free, so the fibre is `4` copies of its positive quadrant. -/
theorem Fib_card_dvd_four {c p : ℕ} (hc : 8 ∣ c) (hp : p % 8 = 5) (z : ℤ) :
    4 ∣ (Fib c p z).ncard := by
  have hne : ∀ u ∈ Fib c p z, u.1 ≠ 0 ∧ u.2 ≠ 0 := fun u hu => Fib_ne_zero hc hp hu
  have h1 : (Fib c p z).ncard
      = 2 * ({u ∈ Fib c p z | 0 < u.1} : Set (ℤ × ℤ)).ncard :=
    ncard_eq_two_mul_of_fst_flip (Fib_finite c p z)
      (fun u hu => Fib_neg_fst.2 hu) (fun u hu => (hne u hu).1)
  have hsub : ({u ∈ Fib c p z | 0 < u.1} : Set (ℤ × ℤ)).Finite :=
    (Fib_finite c p z).subset (fun u hu => hu.1)
  have h2 : ({u ∈ Fib c p z | 0 < u.1} : Set (ℤ × ℤ)).ncard
      = 2 * ({u ∈ {u ∈ Fib c p z | 0 < u.1} | 0 < u.2} : Set (ℤ × ℤ)).ncard :=
    ncard_eq_two_mul_of_snd_flip hsub (fun u hu => ⟨Fib_neg_snd.2 hu.1, hu.2⟩)
      (fun u hu => (hne u hu.1).2)
  rw [h1, h2]
  exact ⟨_, by ring⟩


/- ## S6 (A) the `z != 0` part: a free `(Z/2)^3` action, hence `8 | ncard` -/

/-- A single free sign flip: a finite set with an involution `σ` that negates the integer
coordinate `f` and has no point with `f u = 0` has exactly twice as many points with `f u > 0`
as without. (Apply it once per coordinate.) -/
lemma ncard_eq_two_mul_of_flip {β : Type*} {s : Set β} (hs : s.Finite) (σ : β → β)
    (hmem : ∀ u ∈ s, σ u ∈ s) (hinv : ∀ u, σ (σ u) = u) (f : β → ℤ)
    (hf : ∀ u, f (σ u) = -f u) (hne : ∀ u ∈ s, f u ≠ 0) :
    s.ncard = 2 * ({u ∈ s | 0 < f u} : Set β).ncard := by
  have ht : ({u ∈ s | 0 < f u} : Set β).Finite := hs.subset (fun u hu => hu.1)
  have hn : ({u ∈ s | f u < 0} : Set β).Finite := hs.subset (fun u hu => hu.1)
  have heq : ({u ∈ s | f u < 0} : Set β).ncard = ({u ∈ s | 0 < f u} : Set β).ncard := by
    refine Set.ncard_congr' ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨u, hu, hu0⟩
      exact ⟨σ u, ⟨hmem u hu, by rw [hf u]; simpa using hu0⟩⟩
    · rintro ⟨u, hu, hu0⟩
      exact ⟨σ u, ⟨hmem u hu, by rw [hf u]; simpa using hu0⟩⟩
    · rintro ⟨u, hu, hu0⟩
      exact Subtype.ext (hinv u)
    · rintro ⟨u, hu, hu0⟩
      exact Subtype.ext (hinv u)
  have hdisj : Disjoint ({u ∈ s | 0 < f u} : Set β) {u ∈ s | f u < 0} := by
    rw [Set.disjoint_left]
    rintro u ⟨_, h1⟩ ⟨_, h2⟩
    linarith
  have hunion : s = ({u ∈ s | 0 < f u} : Set β) ∪ {u ∈ s | f u < 0} := by
    ext u
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hu
      rcases lt_or_gt_of_ne (hne u hu) with hlt | hgt
      · exact Or.inr ⟨hu, hlt⟩
      · exact Or.inl ⟨hu, hgt⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  have hstep : s.ncard = ({u ∈ s | 0 < f u} : Set β).ncard
      + ({u ∈ s | f u < 0} : Set β).ncard := by
    conv_lhs => rw [hunion]
    rw [Set.ncard_union_eq hdisj ht hn]
  rw [hstep, heq]
  ring

/-- The `z != 0` part of `Quad c p`. -/
def QuadNZ (c p : ℕ) : Set (ℤ × ℤ × ℤ) := {v ∈ Quad c p | v.2.2 ≠ 0}

/-- The `z = 0` part of `Quad c p`. -/
def QuadZ0 (c p : ℕ) : Set (ℤ × ℤ × ℤ) := {v ∈ Quad c p | v.2.2 = 0}

lemma mem_QuadNZ {c p : ℕ} {v : ℤ × ℤ × ℤ} :
    v ∈ QuadNZ c p ↔ (v ∈ Quad c p ∧ v.2.2 ≠ 0) := Iff.rfl

lemma mem_QuadZ0 {c p : ℕ} {v : ℤ × ℤ × ℤ} :
    v ∈ QuadZ0 c p ↔ (v ∈ Quad c p ∧ v.2.2 = 0) := Iff.rfl

/-- The `x`- and `y`-coordinates in `Quad c p` never vanish when `p % 8 = 5` and `8 | c`. -/
lemma Quad_ne_zero {c p : ℕ} (hc : 8 ∣ c) (hp : p % 8 = 5) {v : ℤ × ℤ × ℤ}
    (hv : v ∈ Quad c p) : v.1 ≠ 0 ∧ v.2.1 ≠ 0 :=
  Fib_ne_zero (c := c) (p := p) (z := v.2.2) (u := (v.1, v.2.1)) hc hp hv

/-- **(A)** For `p % 8 = 5`, `8 | c`, `1 <= c`: the `z != 0` part of `Quad c p` has cardinality
divisible by `8`: the three flips `x ↦ -x`, `y ↦ -y`, `z ↦ -z` act freely (no `x = 0`,
no `y = 0`, no `z = 0`), so every orbit has `8` elements. -/
theorem QuadNZ_ncard_dvd_eight {c p : ℕ} (hc1 : 1 ≤ c) (hc : 8 ∣ c) (hp : p % 8 = 5) :
    8 ∣ (QuadNZ c p).ncard := by
  have hs : (QuadNZ c p).Finite := (Quad_finite c p hc1).subset (fun v hv => hv.1)
  have hne1 : ∀ v ∈ QuadNZ c p, v.1 ≠ 0 := fun v hv => (Quad_ne_zero hc hp hv.1).1
  have hne2 : ∀ v ∈ QuadNZ c p, v.2.1 ≠ 0 := fun v hv => (Quad_ne_zero hc hp hv.1).2
  have hne3 : ∀ v ∈ QuadNZ c p, v.2.2 ≠ 0 := fun v hv => hv.2
  set s1 : Set (ℤ × ℤ × ℤ) := {v ∈ QuadNZ c p | 0 < v.1} with hs1eq
  set s2 : Set (ℤ × ℤ × ℤ) := {v ∈ s1 | 0 < v.2.1} with hs2eq
  set s3 : Set (ℤ × ℤ × ℤ) := {v ∈ s2 | 0 < v.2.2} with hs3eq
  have h1 : (QuadNZ c p).ncard = 2 * s1.ncard :=
    ncard_eq_two_mul_of_flip hs (fun v => (-v.1, v.2.1, v.2.2))
      (fun v hv => ⟨Quad_neg_fst.2 hv.1, hv.2⟩) (fun v => by simp)
      (fun v => v.1) (fun v => rfl) hne1
  have hfin1 : s1.Finite := hs.subset (fun v hv => hv.1)
  have h2 : s1.ncard = 2 * s2.ncard :=
    ncard_eq_two_mul_of_flip hfin1 (fun v => (v.1, -v.2.1, v.2.2))
      (fun v hv => ⟨⟨Quad_neg_snd.2 hv.1.1, hv.1.2⟩, hv.2⟩) (fun v => by simp)
      (fun v => v.2.1) (fun v => rfl) (fun v hv => hne2 v hv.1)
  have hfin2 : s2.Finite := hfin1.subset (fun v hv => hv.1)
  have h3 : s2.ncard = 2 * s3.ncard :=
    ncard_eq_two_mul_of_flip hfin2 (fun v => (v.1, v.2.1, -v.2.2))
      (fun v hv => ⟨⟨⟨Quad_neg_z.2 hv.1.1.1, by simpa using hv.1.1.2⟩, hv.1.2⟩, hv.2⟩)
      (fun v => by simp) (fun v => v.2.2) (fun v => rfl) (fun v hv => hne3 v hv.1.1)
  rw [h1, h2, h3]
  exact ⟨s3.ncard, by ring⟩

/- ## S7 (B) the `z = 0` part: the same set for `c = 8` and `c = 32`, of size `4 S` -/

/-- The `z = 0` part of `Quad c p` is the `z`-fibre `Fib c p 0` (read off `(x,y)`). -/
lemma QuadZ0_ncard_eq_fib (c p : ℕ) : (QuadZ0 c p).ncard = (Fib c p 0).ncard := by
  refine Set.ncard_congr (s := QuadZ0 c p) (t := Fib c p 0) (fun v _ => (v.1, v.2.1)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hv, hz⟩ := ha
    simp only [Quad, Set.mem_ofPred_eq] at hv
    rw [hz] at hv
    simpa [Fib] using hv
  · intro a b ha hb heq
    obtain ⟨_, hza⟩ := ha
    obtain ⟨_, hzb⟩ := hb
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    exact Prod.ext h1 (Prod.ext h2 (by rw [hza, hzb]))
  · intro b hb
    have h : (p : ℤ) = 4 * b.1 ^ 2 + b.2 ^ 2 + c * (0 : ℤ) ^ 2 := hb
    exact ⟨(b.1, b.2, 0), ⟨h, rfl⟩, rfl⟩

/-- **(B)** For `p % 8 = 5`, `8 | c`, `1 <= c`: the `z = 0` part of `Quad c p` has cardinality
`4 S`, `S` the number of positive solutions of `p = 4x^2 + y^2` (the two free sign flips
`x ↦ -x`, `y ↦ -y` of the fibre `Fib c p 0`). -/
theorem QuadZ0_ncard_eq_four_mul_S {c p : ℕ} (hc : 8 ∣ c) (hp : p % 8 = 5) :
    (QuadZ0 c p).ncard
      = 4 * {u : ℤ × ℤ | 0 < u.1 ∧ 0 < u.2 ∧ (p : ℤ) = 4 * u.1 ^ 2 + u.2 ^ 2}.ncard := by
  have hs : (Fib c p 0).Finite := Fib_finite c p 0
  have h1 : (Fib c p 0).ncard = 2 * ({u ∈ Fib c p 0 | 0 < u.1} : Set (ℤ × ℤ)).ncard :=
    ncard_eq_two_mul_of_fst_flip hs (fun u hu => Fib_neg_fst.2 hu)
      (fun u hu => (Fib_ne_zero hc hp hu).1)
  have hfin1 : ({u ∈ Fib c p 0 | 0 < u.1} : Set (ℤ × ℤ)).Finite :=
    hs.subset (fun u hu => hu.1)
  obtain h2 := ncard_eq_two_mul_of_snd_flip hfin1
    (fun u hu => ⟨Fib_neg_snd.2 hu.1, hu.2⟩) (fun u hu => (Fib_ne_zero hc hp hu.1).2)
  have hset : ({u ∈ ({u ∈ Fib c p 0 | 0 < u.1} : Set (ℤ × ℤ)) | 0 < u.2} : Set (ℤ × ℤ)).ncard
      = {u : ℤ × ℤ | 0 < u.1 ∧ 0 < u.2 ∧ (p : ℤ) = 4 * u.1 ^ 2 + u.2 ^ 2}.ncard := by
    congr 1
    ext u
    simp only [Fib, Set.mem_ofPred_eq, pow_two, mul_zero, add_zero]
    tauto
  rw [QuadZ0_ncard_eq_fib, h1, h2, hset]
  ring

/-- **(A) glue**: for `p % 8 = 5`, `8 | c`, `1 <= c`,
`(Quad c p).ncard = 8 k + 4 S`: split off the `z = 0` part, which is `4 S`, from the
`z != 0` part, which is a multiple of `8`. -/
theorem Quad_ncard_eq_eight_mul_add {c p : ℕ} (hc1 : 1 ≤ c) (hc : 8 ∣ c) (hp : p % 8 = 5) :
    ∃ k : ℕ, (Quad c p).ncard
      = 8 * k + 4 * {u : ℤ × ℤ | 0 < u.1 ∧ 0 < u.2 ∧ (p : ℤ) = 4 * u.1 ^ 2 + u.2 ^ 2}.ncard := by
  have hquad : (Quad c p).Finite := Quad_finite c p hc1
  have hfin : (QuadNZ c p).Finite := hquad.subset (fun v hv => hv.1)
  have hfin0 : (QuadZ0 c p).Finite := hquad.subset (fun v hv => hv.1)
  have hdisj : Disjoint (QuadNZ c p) (QuadZ0 c p) := by
    rw [Set.disjoint_left]
    rintro v ⟨_, h1⟩ ⟨_, h2⟩
    exact h1 h2
  have hunion : Quad c p = QuadNZ c p ∪ QuadZ0 c p := by
    ext v
    constructor
    · intro hv
      by_cases h : v.2.2 = 0
      · exact Or.inr ⟨hv, h⟩
      · exact Or.inl ⟨hv, h⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  obtain ⟨k, hk⟩ := QuadNZ_ncard_dvd_eight hc1 hc hp
  refine ⟨k, ?_⟩
  have hstep : (Quad c p).ncard = (QuadNZ c p).ncard + (QuadZ0 c p).ncard := by
    conv_lhs => rw [hunion]
    rw [Set.ncard_union_eq hdisj hfin hfin0]
  rw [hstep, hk, QuadZ0_ncard_eq_four_mul_S hc hp]

end OMA.TunnellA

/-
Lemma S for the Tunnell even converse step CongruentNumber.Tunnell_even_converse.R1.H2.R2.H1:
the arithmetic core (two-square uniqueness, existence, the exact positive count, and the
reformulation of the C/D count equations for n = 2p).

Main results (all kernel-checked, no unproved holes):
* `two_sq_unique`: for a prime p, two representations p = A^2+B^2 = C^2+D^2 with all four
  coordinates positive agree up to order.  (Elementary: Brahmagupta-Fibonacci + divisibility.)
* `four_sq_unique` / `four_sq_exists` / `four_sq_card`: for prime p % 8 = 5, the set
  {(x,y) : ℕ×ℕ | 1 ≤ x ∧ 1 ≤ y ∧ 4x^2 + y^2 = p} has cardinality exactly 1.
* `reform_C` / `reform_D`: the Tunnell C(2p)/D(2p) reformulation by division by 2.

Attribution: the mathematics is classical (Fermat two-square theorem, Brahmagupta-Fibonacci
identity, Tunnell 1983); this file is a formalisation.
-/

namespace Sw69k712c

/-! ## Uniqueness of the two-square representation of a prime -/

/-- Brahmagupta–Fibonacci identity. -/
theorem brahmagupta_fibonacci (A B C D : ℤ) :
    (A * C - B * D) ^ 2 + (A * D + B * C) ^ 2 = (A ^ 2 + B ^ 2) * (C ^ 2 + D ^ 2) := by
  ring

/-- Factorisation identity: `(AD-BC)(AD+BC) = p (D²-B²)` when `A²+B²=C²+D²=p`. -/
theorem factor_identity {p : ℕ} {A B C D : ℤ}
    (h1 : A ^ 2 + B ^ 2 = (p : ℤ)) (h2 : C ^ 2 + D ^ 2 = (p : ℤ)) :
    (A * D - B * C) * (A * D + B * C) = (p : ℤ) * (D ^ 2 - B ^ 2) := by
  have hA2 : A ^ 2 = (p : ℤ) - B ^ 2 := by linarith
  have hC2 : C ^ 2 = (p : ℤ) - D ^ 2 := by linarith
  calc
    (A * D - B * C) * (A * D + B * C) = A ^ 2 * D ^ 2 - B ^ 2 * C ^ 2 := by ring
    _ = ((p : ℤ) - B ^ 2) * D ^ 2 - B ^ 2 * ((p : ℤ) - D ^ 2) := by rw [hA2, hC2]
    _ = (p : ℤ) * (D ^ 2 - B ^ 2) := by ring

/-- Factorisation identity form 2: `(AC-BD)(AC+BD) = p (C²-B²)`. -/
theorem factor_identity2 {p : ℕ} {A B C D : ℤ}
    (h1 : A ^ 2 + B ^ 2 = (p : ℤ)) (h2 : C ^ 2 + D ^ 2 = (p : ℤ)) :
    (A * C - B * D) * (A * C + B * D) = (p : ℤ) * (C ^ 2 - B ^ 2) := by
  have hA2 : A ^ 2 = (p : ℤ) - B ^ 2 := by linarith
  have hD2 : D ^ 2 = (p : ℤ) - C ^ 2 := by linarith
  calc
    (A * C - B * D) * (A * C + B * D) = A ^ 2 * C ^ 2 - B ^ 2 * D ^ 2 := by ring
    _ = ((p : ℤ) - B ^ 2) * C ^ 2 - B ^ 2 * ((p : ℤ) - C ^ 2) := by rw [hA2, hD2]
    _ = (p : ℤ) * (C ^ 2 - B ^ 2) := by ring

/-- Uniqueness (up to order) of a representation of a prime as a sum of two positive squares. -/
theorem two_sq_unique {p : ℕ} (hp : p.Prime) {A B C D : ℤ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (h1 : A ^ 2 + B ^ 2 = (p : ℤ)) (h2 : C ^ 2 + D ^ 2 = (p : ℤ)) :
    (C = A ∧ D = B) ∨ (C = B ∧ D = A) := by
  have hP : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  -- square bounds
  have hAsq : A ^ 2 < (p : ℤ) := by nlinarith [sq_pos_of_pos hB]
  have hBsq : B ^ 2 < (p : ℤ) := by nlinarith [sq_pos_of_pos hA]
  have hCsq : C ^ 2 < (p : ℤ) := by nlinarith [sq_pos_of_pos hD]
  have hDsq : D ^ 2 < (p : ℤ) := by nlinarith [sq_pos_of_pos hC]
  -- product bounds
  have hADpos : 0 < A * D := mul_pos hA hD
  have hBCpos : 0 < B * C := mul_pos hB hC
  have hADsq : (A * D) ^ 2 < (p : ℤ) ^ 2 := by
    have hs1 : A ^ 2 * D ^ 2 < (p : ℤ) * D ^ 2 :=
      mul_lt_mul_of_pos_right hAsq (by positivity)
    have hs2 : (p : ℤ) * D ^ 2 < (p : ℤ) * (p : ℤ) :=
      mul_lt_mul_of_pos_left hDsq hP
    nlinarith [hs1, hs2]
  have hBCsq : (B * C) ^ 2 < (p : ℤ) ^ 2 := by
    have hs1 : B ^ 2 * C ^ 2 < (p : ℤ) * C ^ 2 :=
      mul_lt_mul_of_pos_right hBsq (by positivity)
    have hs2 : (p : ℤ) * C ^ 2 < (p : ℤ) * (p : ℤ) :=
      mul_lt_mul_of_pos_left hCsq hP
    nlinarith [hs1, hs2]
  have hADlt : A * D < (p : ℤ) := by nlinarith [hADpos, hADsq, hP]
  have hBClt : B * C < (p : ℤ) := by nlinarith [hBCpos, hBCsq, hP]
  -- divisibility:  p | (AD-BC)(AD+BC)
  have hid := factor_identity h1 h2
  have hdiv : (p : ℤ) ∣ (A * D - B * C) * (A * D + B * C) := by
    rw [hid]; exact dvd_mul_right _ _
  rcases Int.Prime.dvd_mul' hp hdiv with hd | hd
  · -- p | AD - BC  ⟹  AD = BC
    have hADBC : A * D = B * C := by
      by_cases h : 0 ≤ A * D - B * C
      · have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt h (by linarith) hd
        linarith
      · push_neg at h
        have hd' : (p : ℤ) ∣ B * C - A * D := by
          simpa using dvd_neg.mpr hd
        have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt (by linarith) (by linarith) hd'
        linarith
    -- then D^2 = B^2, from  p (D^2-B^2) = 0
    have hD2 : D ^ 2 = B ^ 2 := by
      have hzero : (p : ℤ) * (D ^ 2 - B ^ 2) = 0 := by
        rw [← hid, hADBC]; ring
      rcases mul_eq_zero.mp hzero with h | h
      · exact absurd h (ne_of_gt hP)
      · linarith
    have hDB : D = B := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hD2 with h | h
      · exact h
      · linarith
    have hCA : C = A := by
      have hC2A2 : C ^ 2 = A ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hC2A2 with h | h
      · exact h
      · linarith
    exact Or.inl ⟨hCA, hDB⟩
  · -- p | AD + BC  ⟹  AD + BC = p
    have hADBC : A * D + B * C = (p : ℤ) := by
      have hd' : (p : ℤ) ∣ (A * D + B * C) - (p : ℤ) :=
        dvd_sub hd (dvd_refl _)
      by_cases h : 0 ≤ (A * D + B * C) - (p : ℤ)
      · have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt h (by linarith) hd'
        linarith
      · push_neg at h
        have hd'' : (p : ℤ) ∣ (p : ℤ) - (A * D + B * C) := by
          simpa using dvd_neg.mpr hd'
        have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt (by linarith) (by linarith) hd''
        linarith
    -- Brahmagupta-Fibonacci gives AC = BD
    have hAC : A * C = B * D := by
      have hbf := brahmagupta_fibonacci A B C D
      rw [h1, h2, hADBC] at hbf
      have hsq : (A * C - B * D) ^ 2 = 0 := by nlinarith [hbf]
      have hz : A * C - B * D = 0 := sq_eq_zero_iff.mp hsq
      linarith
    -- then C^2 = B^2, from  p (C^2-B^2) = 0
    have hC2 : C ^ 2 = B ^ 2 := by
      have hid2 := factor_identity2 h1 h2
      have hzero : (p : ℤ) * (C ^ 2 - B ^ 2) = 0 := by
        rw [← hid2, hAC]; ring
      rcases mul_eq_zero.mp hzero with h | h
      · exact absurd h (ne_of_gt hP)
      · linarith
    have hCB : C = B := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hC2 with h | h
      · exact h
      · linarith
    have hDA : D = A := by
      have hD2A2 : D ^ 2 = A ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hD2A2 with h | h
      · exact h
      · linarith
    exact Or.inr ⟨hCB, hDA⟩

/-! ## Lemma S: existence and uniqueness for `4x^2 + y^2 = p`, `p % 8 = 5` -/

/-- Existence of a positive solution of `4x^2 + y^2 = p` for a prime `p % 8 = 5`. -/
theorem four_sq_exists {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5) :
    ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 4 * x ^ 2 + y ^ 2 = p := by
  have hp4 : p % 4 ≠ 3 := by omega
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) hp4
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · exfalso
      have hab' : b ^ 2 = p := by rw [h] at hab; simpa using hab
      have hb_dvd : b ∣ p := by rw [← hab']; exact ⟨b, by ring⟩
      rcases hp.eq_one_or_self_of_dvd b hb_dvd with hb1 | hbp
      · rw [hb1] at hab'; norm_num at hab'; omega
      · rw [hbp] at hab'; nlinarith [hp.two_le]
    · exact h
  have hb_pos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · exfalso
      have hab' : a ^ 2 = p := by rw [h] at hab; simpa using hab
      have ha_dvd : a ∣ p := by rw [← hab']; exact ⟨a, by ring⟩
      rcases hp.eq_one_or_self_of_dvd a ha_dvd with ha1 | hap
      · rw [ha1] at hab'; norm_num at hab'; omega
      · rw [hap] at hab'; nlinarith [hp.two_le]
    · exact h
  have hpodd : Odd p := by rw [Nat.odd_iff]; omega
  have hpar : Even a ∨ Even b := by
    rcases Nat.even_or_odd a with ha | ha
    · exact Or.inl ha
    · rcases Nat.even_or_odd b with hb | hb
      · exact Or.inr hb
      · exfalso
        have h1o : Odd (a ^ 2) := ha.pow
        have h2o : Odd (b ^ 2) := hb.pow
        have hev : Even (a ^ 2 + b ^ 2) := h1o.add_odd h2o
        rw [hab] at hev
        exact (Nat.not_even_iff_odd.mpr hpodd) hev
  rcases hpar with ha | hb
  · obtain ⟨k, hk⟩ := ha
    refine ⟨k, b, by omega, hb_pos, ?_⟩
    rw [hk] at hab
    nlinarith [hab]
  · obtain ⟨k, hk⟩ := hb
    refine ⟨k, a, by omega, ha_pos, ?_⟩
    rw [hk] at hab
    nlinarith [hab]

/-- Uniqueness of the positive solution of `4x^2 + y^2 = p` for a prime `p % 8 = 5`. -/
theorem four_sq_unique {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    {x y x' y' : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : 4 * x ^ 2 + y ^ 2 = p)
    (hx' : 1 ≤ x') (hy' : 1 ≤ y') (h' : 4 * x' ^ 2 + y' ^ 2 = p) :
    x = x' ∧ y = y' := by
  have hnat : (2 * x) ^ 2 + y ^ 2 = p := by nlinarith [h]
  have hnat' : (2 * x') ^ 2 + y' ^ 2 = p := by nlinarith [h']
  have h1 : ((2 * x : ℕ) : ℤ) ^ 2 + (y : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hnat
  have h2 : ((2 * x' : ℕ) : ℤ) ^ 2 + (y' : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hnat'
  have hA : (0 : ℤ) < ((2 * x : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < 2 * x)
  have hB : (0 : ℤ) < (y : ℤ) := by exact_mod_cast (by omega : 0 < y)
  have hC : (0 : ℤ) < ((2 * x' : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < 2 * x')
  have hD : (0 : ℤ) < (y' : ℤ) := by exact_mod_cast (by omega : 0 < y')
  rcases two_sq_unique hp hA hB hC hD h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have e1' : 2 * x' = 2 * x := by exact_mod_cast e1
    have e2' : y' = y := by exact_mod_cast e2
    exact ⟨by omega, by omega⟩
  · -- swapped: 2x' = y and y' = 2x, forcing 4 ∣ p
    have e2' : y' = 2 * x := by exact_mod_cast e2
    exfalso
    have hp4 : p % 4 = 1 := by omega
    have hdvd : p = 4 * (x ^ 2 + x' ^ 2) := by rw [← h']; rw [e2']; ring
    omega

/-- Lemma S in cardinality form: exactly one positive solution of `4x^2 + y^2 = p`. -/
theorem four_sq_card {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5) :
    Nat.card {v : ℕ × ℕ // 1 ≤ v.1 ∧ 1 ≤ v.2 ∧ 4 * v.1 ^ 2 + v.2 ^ 2 = p} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · refine ⟨fun a b => ?_⟩
    obtain ⟨⟨xa, ya⟩, hxa, hya, ha⟩ := a
    obtain ⟨⟨xb, yb⟩, hxb, hyb, hb⟩ := b
    obtain ⟨h1, h2⟩ := four_sq_unique hp hp8 hxa hya ha hxb hyb hb
    subst h1; subst h2
    rfl
  · obtain ⟨x, y, hx, hy, h⟩ := four_sq_exists hp hp8
    exact ⟨⟨(x, y), hx, hy, h⟩⟩

/-- Lemma S in odd form. -/
theorem four_sq_odd {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5) :
    Odd (Nat.card {v : ℕ × ℕ // 1 ≤ v.1 ∧ 1 ≤ v.2 ∧ 4 * v.1 ^ 2 + v.2 ^ 2 = p}) := by
  rw [four_sq_card hp hp8]
  norm_num

/-! ## Reformulation of the Tunnell C/D count equations for `n = 2p` -/

/-- `C(2p)` is the set of integer points of `4x^2 + y^2 + 32z^2 = p`. -/
theorem reform_C (p : ℕ) :
    CongruentNumber.C (2 * p) =
      {v : ℤ × ℤ × ℤ | 4 * v.1 ^ 2 + v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = (p : ℤ)} := by
  ext v
  obtain ⟨x, y, z⟩ := v
  simp only [CongruentNumber.C, Set.mem_setOf_eq, Prod.fst, Prod.snd]
  constructor
  · intro h
    have h2 : (2 : ℤ) * (p : ℤ) = 2 * (4 * x ^ 2 + y ^ 2 + 32 * z ^ 2) := by
      push_cast at h ⊢
      linarith
    have hp' : (p : ℤ) = 4 * x ^ 2 + y ^ 2 + 32 * z ^ 2 := by
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
      linarith
    linarith
  · intro h
    push_cast
    linarith

/-- `D(2p)` is the set of integer points of `4x^2 + y^2 + 8z^2 = p`. -/
theorem reform_D (p : ℕ) :
    CongruentNumber.D (2 * p) =
      {v : ℤ × ℤ × ℤ | 4 * v.1 ^ 2 + v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (p : ℤ)} := by
  ext v
  obtain ⟨x, y, z⟩ := v
  simp only [CongruentNumber.D, Set.mem_setOf_eq, Prod.fst, Prod.snd]
  constructor
  · intro h
    have h2 : (2 : ℤ) * (p : ℤ) = 2 * (4 * x ^ 2 + y ^ 2 + 8 * z ^ 2) := by
      push_cast at h ⊢
      linarith
    have hp' : (p : ℤ) = 4 * x ^ 2 + y ^ 2 + 8 * z ^ 2 := by
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
      linarith
    linarith
  · intro h
    push_cast
    linarith

end Sw69k712c

/-! ## Axiom audit -/


namespace TunnellGlue

/-- `S` over `ℤ` (positive solutions of `4x^2+y^2=p`) is `1`: transport across
`ℤ`/`ℕ` from `Sw69k712c.four_sq_card`. -/
lemma S_Z_eq_one {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5) :
    ({u : ℤ × ℤ | 0 < u.1 ∧ 0 < u.2 ∧ (p : ℤ) = 4 * u.1 ^ 2 + u.2 ^ 2}).ncard = 1 := by
  rw [← Nat.card_coe_set_eq]
  rw [← Sw69k712c.four_sq_card hp hp8]
  refine Nat.card_congr ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨x, y⟩, hx, hy, heq⟩
    have hxeq : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (le_of_lt hx)
    have hyeq : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (le_of_lt hy)
    refine ⟨(x.toNat, y.toNat), ?_, ?_, ?_⟩
    · omega
    · omega
    · have hz : ((4 * (x.toNat) ^ 2 + (y.toNat) ^ 2 : ℕ) : ℤ) = (p : ℤ) := by
        push_cast
        rw [hxeq, hyeq]
        exact heq.symm
      exact_mod_cast hz
  · rintro ⟨⟨a, b⟩, ha, hb, heq⟩
    refine ⟨((a : ℤ), (b : ℤ)), ?_, ?_, ?_⟩
    · have h : (0 : ℤ) < (a : ℤ) := by exact_mod_cast (show 0 < a by omega)
      simpa using h
    · have h : (0 : ℤ) < (b : ℤ) := by exact_mod_cast (show 0 < b by omega)
      simpa using h
    · have h : (p : ℤ) = 4 * (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by exact_mod_cast heq.symm
      simpa using h
  · rintro ⟨⟨x, y⟩, hx, hy, heq⟩
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact Int.toNat_of_nonneg (le_of_lt hx)
    · exact Int.toNat_of_nonneg (le_of_lt hy)
  · rintro ⟨⟨a, b⟩, ha, hb, heq⟩
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact Int.toNat_natCast a
    · exact Int.toNat_natCast b

/-- Final `Int` emod arithmetic: `A = 4S+8k`, `B = 4S+8l`, `S` odd imply `(2A-B) % 8 = 4`. -/
lemma final_mod_arith (A B S k l : ℤ) (hS : S % 2 = 1)
    (hA : A = 4 * S + 8 * k) (hB : B = 4 * S + 8 * l) : (2 * A - B) % 8 = 4 := by
  subst hA hB
  omega

end TunnellGlue

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R2.H1 := by
  intro p hp hp8
  set S : ℕ := ({u : ℤ × ℤ | 0 < u.1 ∧ 0 < u.2 ∧ (p : ℤ) = 4 * u.1 ^ 2 + u.2 ^ 2}).ncard with hSdef
  have hSone : S = 1 := by
    rw [hSdef]
    exact TunnellGlue.S_Z_eq_one hp hp8
  obtain ⟨kC, hC⟩ := OMA.TunnellA.Quad_ncard_eq_eight_mul_add (c := 32) (p := p)
    (by norm_num) (by norm_num) hp8
  obtain ⟨kD, hD⟩ := OMA.TunnellA.Quad_ncard_eq_eight_mul_add (c := 8) (p := p)
    (by norm_num) (by norm_num) hp8
  rw [← hSdef] at hC hD
  rw [OMA.TunnellA.C_even, OMA.TunnellA.D_even]
  have hA : ((OMA.TunnellA.Quad 32 p).ncard : ℤ) = 4 * (S : ℤ) + 8 * (kC : ℤ) := by
    rw [hC]; push_cast; ring
  have hB : ((OMA.TunnellA.Quad 8 p).ncard : ℤ) = 4 * (S : ℤ) + 8 * (kD : ℤ) := by
    rw [hD]; push_cast; ring
  have hSodd : (S : ℤ) % 2 = 1 := by
    rw [hSone]; norm_num
  exact TunnellGlue.final_mod_arith _ _ _ _ _ hSodd hA hB
