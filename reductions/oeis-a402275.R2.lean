-- Credit: @MBimrose
import OMAStatements.S_oeis_a402275
import Mathlib

/-!
# Reduction oeis-a402275.R2: one explicit 14-prime constellation

This reduction weakens the open Hardy-Littlewood/Dickson hypothesis of
`oeis-a402275.R1` to a single explicit admissible 14-tuple of span 112:
`[0,6,16,24,34,42,52,60,66,76,84,94,102,112]`.

`H1` records the combinatorial/verification properties of this tuple (admissibility,
strict ordering, all consecutive gaps at most 10, span greater than 111).
`H2` is the prime-k-tuples assertion that this tuple has infinitely many prime translates.
This is strictly weaker than `oeis-a402275.R1.H2`, which quantifies over every admissible tuple.
The proof of `main` adapts the elementary argument of R1.
-/

namespace OMA.R_oeis_a402275_R2

open OMA.S_oeis_a402275

def H1 : Prop :=
  (([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ).head? = some 0) ∧
  (([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ).getLast? = some 112) ∧
  (([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ).Pairwise (· < ·)) ∧
  (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧
    ∀ x ∈ ([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ), x % p ≠ r) ∧
  (∀ (i : ℕ) (hi : i + 1 < ([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ).length),
    ([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ)[i + 1] -
    ([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ)[i] ≤ 10) ∧
  111 < 112 - 0

/-- Open number-theoretic part: infinitely many prime translates of this one constellation. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N < n ∧
    ∀ x ∈ ([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ), (n + x).Prime

/-- The combinatorial part, proved outright for this tuple. -/
theorem H1_proof : H1 := by
  have hadm : ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧
      ∀ x ∈ ([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ), x % p ≠ r := by
    intro p hp
    by_cases hsmall : p ≤ 14
    · interval_cases p
      · norm_num at hp
      · norm_num at hp
      · exact ⟨1, by norm_num, by decide⟩
      · exact ⟨2, by norm_num, by decide⟩
      · norm_num at hp
      · exact ⟨3, by norm_num, by decide⟩
      · norm_num at hp
      · exact ⟨1, by norm_num, by decide⟩
      · norm_num at hp
      · norm_num at hp
      · norm_num at hp
      · exact ⟨4, by norm_num, by decide⟩
      · norm_num at hp
      · exact ⟨2, by norm_num, by decide⟩
      · norm_num at hp
    · have hgt : 14 < p := by omega
      have hcard : (([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ).toFinset.image (· % p)).card < (Finset.range p).card := by
        rw [Finset.card_range]
        calc (([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ).toFinset.image (· % p)).card
            ≤ ([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ).toFinset.card := Finset.card_image_le
          _ ≤ 14 := by decide
          _ < p := hgt
      obtain ⟨r, hr, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      exact ⟨r, Finset.mem_range.mp hr, fun x hx hxr =>
        hnot (Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, hxr⟩)⟩
  have hgaps : ∀ (i : ℕ) (hi : i + 1 < ([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ).length),
      ([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ)[i + 1] -
      ([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ)[i] ≤ 10 := by
    intro i hi
    have h13 : i < 13 := by simp at hi; omega
    interval_cases i <;> simp
  exact ⟨by decide, by decide, by decide, hadm, hgaps, by norm_num⟩

theorem primeAt_prime (i : ℕ) : (primeAt i).Prime := Nat.prime_nth_prime i

theorem primeAt_strictMono : StrictMono primeAt := Nat.nth_strictMono Nat.infinite_setOf_prime

/-- There are prime gaps larger than 10 beyond any index. -/
private lemma largeGapExists (B : ℕ) : ∃ m : ℕ, B < m ∧ 10 < gap m := by
  let Q : ℕ := max (primeAt (B + 1)) 12 + 24
  let F : ℕ := Q.factorial
  have hQ_ge : 24 ≤ Q := by dsimp [Q]; omega
  have hF_ge : Q ≤ F := Nat.self_le_factorial Q
  have hcomp : ∀ d : ℕ, 2 ≤ d → d ≤ 12 → ¬ (F + d).Prime := by
    intro d hd2 hd12 hp
    have hdQ : d ≤ Q := by dsimp [Q]; omega
    have hdvdF : d ∣ F := Nat.dvd_factorial (by omega) hdQ
    have hdvd : d ∣ F + d := dvd_add hdvdF (dvd_refl d)
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2
    · omega
    · have hpos : 0 < F := Nat.factorial_pos Q
      omega
  have hex : ∃ q : ℕ, F + 2 ≤ q ∧ q.Prime := Nat.exists_infinite_primes (F + 2)
  let q := Nat.find hex
  have hq : F + 2 ≤ q ∧ q.Prime := Nat.find_spec hex
  have hqmin : ∀ r : ℕ, r < q → ¬ (F + 2 ≤ r ∧ r.Prime) :=
    fun r hr => Nat.find_min hex hr
  have hq13 : F + 13 ≤ q := by
    by_contra hlt
    push_neg at hlt
    have hd2 : 2 ≤ q - F := by omega
    have hd12 : q - F ≤ 12 := by omega
    have heq : F + (q - F) = q := by omega
    have hnp := hcomp (q - F) hd2 hd12
    rw [heq] at hnp
    exact hnp hq.2
  let k : ℕ := Nat.count Nat.Prime q
  have hkq : primeAt k = q := by
    change Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q
    exact Nat.nth_count hq.2
  have hkgt : B + 1 < k := by
    by_contra hle
    push_neg at hle
    have hle' : primeAt k ≤ primeAt (B + 1) := primeAt_strictMono.monotone hle
    rw [hkq] at hle'
    have hqgt : primeAt (B + 1) < F + 13 := by
      have h1 : primeAt (B + 1) < Q := by dsimp [Q]; omega
      omega
    omega
  refine ⟨k - 1, by omega, ?_⟩
  have hk_eq : (k - 1) + 1 = k := by omega
  have hgap_eq : gap (k - 1) = q - primeAt (k - 1) := by
    unfold gap
    rw [hk_eq, hkq]
  have hprev_le : primeAt (k - 1) ≤ F + 1 := by
    by_contra hge
    push_neg at hge
    have hrlt : primeAt (k - 1) < q := by
      rw [← hkq]
      exact primeAt_strictMono (by omega)
    exact hqmin (primeAt (k - 1)) hrlt ⟨hge, primeAt_prime (k - 1)⟩
  rw [hgap_eq]
  omega

/-- For every r < 112 there is a consecutive pattern pair x ≤ r < y with y - x ≤ 10. -/
private lemma pattern_cover (r : ℕ) (hr : r < 112) :
    ∃ x y : ℕ,
      x ∈ ([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ) ∧
      y ∈ ([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ) ∧
      x ≤ r ∧ r < y ∧ y - x ≤ 10 := by
  interval_cases r <;> first
    | exact ⟨0, 6, by decide, by decide, by omega, by omega, by norm_num⟩
    | exact ⟨6, 16, by decide, by decide, by omega, by omega, by norm_num⟩
    | exact ⟨16, 24, by decide, by decide, by omega, by omega, by norm_num⟩
    | exact ⟨24, 34, by decide, by decide, by omega, by omega, by norm_num⟩
    | exact ⟨34, 42, by decide, by decide, by omega, by omega, by norm_num⟩
    | exact ⟨42, 52, by decide, by decide, by omega, by omega, by norm_num⟩
    | exact ⟨52, 60, by decide, by decide, by omega, by omega, by norm_num⟩
    | exact ⟨60, 66, by decide, by decide, by omega, by omega, by norm_num⟩
    | exact ⟨66, 76, by decide, by decide, by omega, by omega, by norm_num⟩
    | exact ⟨76, 84, by decide, by decide, by omega, by omega, by norm_num⟩
    | exact ⟨84, 94, by decide, by decide, by omega, by omega, by norm_num⟩
    | exact ⟨94, 102, by decide, by decide, by omega, by omega, by norm_num⟩
    | exact ⟨102, 112, by decide, by decide, by omega, by omega, by norm_num⟩

/-- If n is a prime translate of the pattern, consecutive prime gaps between n and n+112
are at most 10. -/
private lemma gap_le_ten_of_between {n k a b : ℕ}
    (hpr : ∀ x ∈ ([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ),
      (n + x).Prime)
    (ha : primeAt a = n) (hb : primeAt b = n + 112)
    (hak : a ≤ k) (hkb : k < b) : gap k ≤ 10 := by
  have hpk_ge : n ≤ primeAt k := by
    rw [← ha]
    exact primeAt_strictMono.monotone hak
  have hpk_lt : primeAt k < n + 112 := by
    rw [← hb]
    exact primeAt_strictMono hkb
  let r := primeAt k - n
  have hrlt : r < 112 := by dsimp [r]; omega
  obtain ⟨x, y, hxmem, hymem, hxr, hry, hxy⟩ := pattern_cover r hrlt
  have hnx : n + x ≤ primeAt k := by
    dsimp [r] at hxr; omega
  have hny_gt : primeAt k < n + y := by
    dsimp [r] at hry; omega
  have hnyprime : (n + y).Prime := hpr y hymem
  let c := Nat.count Nat.Prime (n + y)
  have hc : primeAt c = n + y := by
    change Nat.nth Nat.Prime (Nat.count Nat.Prime (n + y)) = n + y
    exact Nat.nth_count hnyprime
  have hkc : k < c := by
    by_contra hle
    have hcle : c ≤ k := by omega
    have hle' : primeAt c ≤ primeAt k := primeAt_strictMono.monotone hcle
    rw [hc] at hle'
    omega
  have hnext_le : primeAt (k + 1) ≤ n + y := by
    rw [← hc]
    exact primeAt_strictMono.monotone (by omega)
  unfold gap
  omega

/-- Main reduction: H1 and H2 imply the A402275 target. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402275.main := by
  intro h1 h2 B
  obtain ⟨hhead, hlast, hpw, hadm, hgap10, hspan⟩ := h1
  obtain ⟨m0, hBm0, hgapm0⟩ := largeGapExists B
  let a0 := primeAt m0 - m0
  -- choose a prime translate above primeAt m0
  obtain ⟨n, hn_gt, hpr⟩ := h2 (primeAt m0)
  have hpr' : ∀ x ∈ ([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ),
      (n + x).Prime := hpr
  let a := Nat.count Nat.Prime n
  let b := Nat.count Nat.Prime (n + 112)
  have hpa : primeAt a = n := by
    have h0mem : (0 : ℕ) ∈ ([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ) := by decide
    have hp0 : n.Prime := by simpa using hpr' 0 h0mem
    change Nat.nth Nat.Prime (Nat.count Nat.Prime n) = n
    exact Nat.nth_count hp0
  have hpb : primeAt b = n + 112 := by
    have h112mem : (112 : ℕ) ∈ ([0, 6, 16, 24, 34, 42, 52, 60, 66, 76, 84, 94, 102, 112] : List ℕ) := by decide
    have hp112 : (n + 112).Prime := hpr' 112 h112mem
    change Nat.nth Nat.Prime (Nat.count Nat.Prime (n + 112)) = n + 112
    exact Nat.nth_count hp112
  have hm_lt_a : m0 < a := by
    by_contra hle
    push_neg at hle
    have h1' : primeAt m0 < primeAt a := by rw [hpa]; omega
    have h2' : primeAt a ≤ primeAt m0 := primeAt_strictMono.monotone hle
    omega
  have hab : a ≤ b := by
    by_contra hlt
    push_neg at hlt
    have hlt' : primeAt b < primeAt a := primeAt_strictMono hlt
    rw [hpa, hpb] at hlt'
    omega
  -- right endpoint large gap at or after b
  obtain ⟨r0, hbr0, hgr0⟩ := largeGapExists b
  have hexb : ∃ r : ℕ, b ≤ r ∧ 10 < gap r := ⟨r0, by omega, hgr0⟩
  let j := Nat.find hexb
  have hj : b ≤ j ∧ 10 < gap j := Nat.find_spec hexb
  have hjmin : ∀ k : ℕ, b ≤ k → k < j → ¬ (10 < gap k) := by
    intro k hbk hkj hgt
    exact Nat.find_min hexb hkj ⟨hbk, hgt⟩
  -- left endpoint: last large gap in [m0, a)
  let S : Finset ℕ := Finset.filter (fun k => 10 < gap k) (Finset.Ico m0 a)
  have hSne : S.Nonempty := by
    refine ⟨m0, ?_⟩
    simp [S, hm_lt_a, hgapm0]
  let m := S.max' hSne
  have hm_mem : m ∈ S := S.max'_mem hSne
  have hm_prop : m0 ≤ m ∧ m < a ∧ 10 < gap m := by
    have hmem := hm_mem
    simp [S] at hmem
    exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩
  have hmmax : ∀ k : ℕ, m0 ≤ k → k < a → 10 < gap k → k ≤ m := by
    intro k hm0k hka hkg
    have hkS : k ∈ S := by simp [S, hm0k, hka, hkg]
    exact Finset.le_max' S k hkS
  let i := m + 1
  have hm0m : m0 ≤ m := hm_prop.1
  have hma : m < a := hm_prop.2.1
  have hgapi : 10 < gap (i - 1) := by
    have hi1 : i - 1 = m := by omega
    rw [hi1]
    exact hm_prop.2.2
  refine ⟨i, j, ?_, ?_, ?_⟩
  · -- B < i
    omega
  · -- IsCluster i j
    refine ⟨?_, Or.inr hgapi, ?_, hj.2⟩
    · omega
    · intro k hk
      have hkI := Finset.mem_Ico.mp hk
      have hik : i ≤ k := hkI.1
      have hkj : k < j := hkI.2
      by_cases hka : k < a
      · have hm0k : m0 ≤ k := by omega
        by_contra hgt
        push_neg at hgt
        have hkm : k ≤ m := hmmax k hm0k hka hgt
        omega
      · push_neg at hka
        by_cases hkb : k < b
        · exact gap_le_ten_of_between hpr' hpa hpb hka hkb
        · push_neg at hkb
          by_contra hgt
          have hg : 10 < gap k := by omega
          exact (hjmin k hkb hkj) hg
  · -- span > 111
    have hia : i ≤ a := by omega
    have hbj : b ≤ j := hj.1
    have hle1 : primeAt i ≤ primeAt a := primeAt_strictMono.monotone hia
    have hle2 : primeAt b ≤ primeAt j := primeAt_strictMono.monotone hbj
    rw [hpa] at hle1
    rw [hpb] at hle2
    omega


end OMA.R_oeis_a402275_R2
