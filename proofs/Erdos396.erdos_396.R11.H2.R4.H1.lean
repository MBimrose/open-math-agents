import OMAReductions.R_Erdos396_erdos_396_R11_H2_R4
import Mathlib.Tactic

/-!
# H1 of reduction `R11.H2.R4`: the pigeonhole square-sieve bound

The statement is `def H1` of the merged parent reduction `R11.H2.R4`
(commit dd80150c0711b09c6801ed49bace4ceb784e7a5e, credited to @JustinFleenor).

* for fixed `i` and a prime `p > B ≥ k + 1`, `p ∤ M` (else `p ∣ 1 + i ≤ k + 1 < p`);
* hence `M * (t + 1) ≡ 1 + i (mod p ^ 2)` has a single residue class, so at most `T / p ^ 2 + 1`
  values of `t < T` satisfy it (two solutions differ by a multiple of `p ^ 2`);
* only primes with `p ^ 2 ≤ M * T` can occur, and there are at most `Nat.sqrt (M * T)` of them;
* `∑_{p > B} 1 / p ^ 2 ≤ ∑_{n > B} 1 / (n (n - 1)) = 1 / B` by telescoping.
-/

namespace OMA.R_Erdos396_erdos_396_R11_H2_R4_H1

open Finset

/-- A finite set of naturals below `T` whose elements are pairwise `q`-separated has at most
`T / q + 1` elements: `t ↦ t / q` is injective on `S` and maps `S` into `range (T / q + 1)`. -/
lemma card_le_of_gap {T q : ℕ} (hq : 0 < q) {S : Finset ℕ} (hS : ∀ t ∈ S, t < T)
    (hgap : ∀ t ∈ S, ∀ t' ∈ S, t < t' → q ≤ t' - t) : S.card ≤ T / q + 1 := by
  have hinj : Set.InjOn (fun t => t / q) ↑S := by
    intro t ht t' ht' heq
    have heq' : t / q = t' / q := heq
    rcases Nat.lt_trichotomy t t' with h | h | h
    · exfalso
      have hg := hgap t ht t' ht' h
      have hmul : (t / q + 1) * q ≤ t' := by
        have h1 : t / q * q ≤ t := Nat.div_mul_le_self t q
        have h2 : (t / q + 1) * q = t / q * q + q := by ring
        omega
      have h2 : t / q + 1 ≤ t' / q := (Nat.le_div_iff_mul_le hq).mpr hmul
      omega

    · exact h
    · exfalso
      have hg := hgap t' ht' t ht h
      have hmul : (t' / q + 1) * q ≤ t := by
        have h1 : t' / q * q ≤ t' := Nat.div_mul_le_self t' q
        have h2 : (t' / q + 1) * q = t' / q * q + q := by ring
        omega
      have h2 : t' / q + 1 ≤ t / q := (Nat.le_div_iff_mul_le hq).mpr hmul
      omega
  have hsub : S.image (fun t => t / q) ⊆ Finset.range (T / q + 1) := by
    intro m hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_range]
    have hle : t / q ≤ T / q := Nat.div_le_div_right (le_of_lt (hS t ht))
    omega
  calc S.card = (S.image (fun t => t / q)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (T / q + 1)).card := Finset.card_le_card hsub
    _ = T / q + 1 := Finset.card_range _

/-- Single residue class mod `p ^ 2`: if `p` is prime, `p ∤ M` and `1 + i ≤ M`, then at most
`T / p ^ 2 + 1` values of `t < T` satisfy `p ^ 2 ∣ M * (t + 1) - 1 - i`. -/
lemma card_sq_dvd_le {M i p T : ℕ} (hp : p.Prime) (hiM : i + 1 ≤ M) (hM : ¬ p ∣ M) :
    ((Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)).card ≤ T / (p ^ 2) + 1 := by
  have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
  refine card_le_of_gap hp2 (S := (Finset.range T).filter
    (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i))
    (fun t ht => Finset.mem_range.mp (Finset.mem_filter.mp ht).1) ?_
  intro t ht t' ht' hlt
  obtain ⟨htT, hdt⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht'T, hdt'⟩ := Finset.mem_filter.mp ht'
  have hiM' : 1 + i ≤ M := by omega
  have hMt : 1 + i ≤ M * (t + 1) :=
    le_trans hiM' (Nat.le_mul_of_pos_right M (Nat.succ_pos t))
  have hle : M * (t + 1) - 1 - i ≤ M * (t' + 1) - 1 - i := by
    have h1 : t + 1 ≤ t' + 1 := by omega
    have h2 := Nat.mul_le_mul_left M h1
    omega
  have hA' : M * (t' + 1) = M * (t + 1) + M * (t' - t) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hstep : M * (t' + 1) - (1 + i) = (M * (t + 1) - (1 + i)) + M * (t' - t) := by
    rw [hA']
    exact Nat.sub_add_comm hMt
  have hsub : p ^ 2 ∣ M * (t' - t) := by
    have h1 : p ^ 2 ∣ (M * (t' + 1) - 1 - i) - (M * (t + 1) - 1 - i) :=
      Nat.dvd_sub hdt' hdt
    have e1 : M * (t' + 1) - 1 - i = M * (t' + 1) - (1 + i) := Nat.sub_sub _ 1 i
    have e2 : M * (t + 1) - 1 - i = M * (t + 1) - (1 + i) := Nat.sub_sub _ 1 i
    have h2 : (M * (t' + 1) - 1 - i) - (M * (t + 1) - 1 - i) = M * (t' - t) := by
      rw [e1, e2, hstep, Nat.add_sub_cancel_left]
    rwa [h2] at h1
  have hcop : Nat.Coprime (p ^ 2) M := by
    have hcp : Nat.Coprime p M := (hp.coprime_iff_not_dvd).mpr hM
    exact hcp.pow_left 2
  have hsub2 : p ^ 2 ∣ (t' - t) * M := by rw [Nat.mul_comm]; exact hsub
  have hdvd : p ^ 2 ∣ t' - t := hcop.dvd_of_dvd_mul_right hsub2
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd

/-- Telescoping: `∑_{n=B+1}^{N} (1/(n-1) - 1/n) = 1/B - 1/N` for `B ≤ N`, over `ℚ`. -/
lemma sum_Ico_telescope (B N : ℕ) (hBN : B ≤ N) :
    (∑ n ∈ Finset.Ico (B + 1) (N + 1), ((1 : ℚ) / ((n : ℚ) - 1) - 1 / (n : ℚ)))
      = 1 / (B : ℚ) - 1 / (N : ℚ) := by
  induction N with
  | zero =>
    have hB0 : B = 0 := by omega
    subst hB0
    simp
  | succ m ih =>
    rcases Nat.lt_or_ge B (m + 1) with hlt | hge
    · rw [Finset.sum_Ico_succ_top (by omega : B + 1 ≤ m + 1), ih (by omega)]
      have hcast : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; ring
      have hsub1 : ((m : ℚ) + 1 - 1) = (m : ℚ) := by ring
      rw [hcast, hsub1]
      ring
    · have hB : B = m + 1 := by omega
      subst hB
      rw [Finset.Ico_self, Finset.sum_empty]
      simp

/-- `∑_{n=B+1}^{N} 1 / n ^ 2 ≤ 1 / B`, the sharp telescoped square-harmonic bound. -/
lemma sum_Ico_inv_sq_le (B N : ℕ) (hB : 0 < B) :
    (∑ n ∈ Finset.Ico (B + 1) (N + 1), (1 : ℚ) / (n : ℚ) ^ 2) ≤ 1 / (B : ℚ) := by
  have hterm : ∀ n ∈ Finset.Ico (B + 1) (N + 1),
      (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 / ((n : ℚ) - 1) - 1 / (n : ℚ) := by
    intro n hn
    have hn2 : 2 ≤ n := by
      have := (Finset.mem_Ico.mp hn).1
      omega
    have hn0 : (0 : ℚ) < (n : ℚ) := by
      have h : (0 : ℕ) < n := by omega
      exact_mod_cast h
    have hn1 : (0 : ℚ) < (n : ℚ) - 1 := by
      have h : (1 : ℕ) < n := by omega
      have h' : (1 : ℚ) < (n : ℚ) := by exact_mod_cast h
      linarith
    have key : 1 / ((n : ℚ) - 1) - 1 / (n : ℚ) - 1 / (n : ℚ) ^ 2
        = 1 / (((n : ℚ) - 1) * (n : ℚ) ^ 2) := by
      field_simp
      ring
    have hpos : (0 : ℚ) < 1 / (((n : ℚ) - 1) * (n : ℚ) ^ 2) := by positivity
    linarith
  rcases Nat.lt_or_ge N B with hlt | hge
  · have hzero : (∑ n ∈ Finset.Ico (B + 1) (N + 1), (1 : ℚ) / (n : ℚ) ^ 2) = 0 := by
      refine Finset.sum_eq_zero (fun n hn => ?_)
      exfalso
      have h1 := (Finset.mem_Ico.mp hn).1
      have h2 := (Finset.mem_Ico.mp hn).2
      omega
    rw [hzero]
    positivity
  · calc (∑ n ∈ Finset.Ico (B + 1) (N + 1), (1 : ℚ) / (n : ℚ) ^ 2)
        ≤ ∑ n ∈ Finset.Ico (B + 1) (N + 1), (1 / ((n : ℚ) - 1) - 1 / (n : ℚ)) :=
          Finset.sum_le_sum hterm
      _ = 1 / (B : ℚ) - 1 / (N : ℚ) := sum_Ico_telescope B N hge
      _ ≤ 1 / (B : ℚ) := by
          have h1 : (0 : ℚ) ≤ 1 / (N : ℚ) := by positivity
          linarith

/-- The prime-restricted harmonic bound `∑_{B < p, p prime, p ≤ N} 1 / p ^ 2 ≤ 1 / B`. -/
lemma sum_primes_inv_sq_le (B N : ℕ) (hB : 0 < B) :
    (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ B < p), (1 : ℚ) / (p : ℚ) ^ 2)
      ≤ 1 / (B : ℚ) := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (sum_Ico_inv_sq_le B N hB)
  · intro p hp
    obtain ⟨hp1, hpp, hBp⟩ := Finset.mem_filter.mp hp
    have hple : p ≤ N := by simpa using Finset.mem_range.mp hp1
    have h2 : 2 ≤ p := hpp.two_le
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro p _ _; positivity

/-- At most `Nat.sqrt (M * T)` primes `p > B` satisfy `p ^ 2 ≤ M * T`. -/
lemma card_primes_le_sqrt (B M T : ℕ) :
    ((Finset.Ico 1 (Nat.sqrt (M * T) + 1)).filter (fun p => p.Prime ∧ B < p)).card
      ≤ Nat.sqrt (M * T) := by
  calc ((Finset.Ico 1 (Nat.sqrt (M * T) + 1)).filter (fun p => p.Prime ∧ B < p)).card
      ≤ (Finset.Ico 1 (Nat.sqrt (M * T) + 1)).card := Finset.card_filter_le _ _
    _ = Nat.sqrt (M * T) := by
        rw [Nat.card_Ico, Nat.add_sub_cancel]

/-- Pigeonhole square-sieve bound over progression endpoints `t < T`. -/
theorem H1 : OMA.R_Erdos396_erdos_396_R11_H2_R4.H1 := by
  intro k B M T hkB hkM
  classical
  set P : Finset ℕ := (Finset.Ico 1 (Nat.sqrt (M * T) + 1)).filter (fun p => p.Prime ∧ B < p) with hP
  set bad : Finset ℕ := (Finset.range T).filter (fun t => ∃ i : ℕ, i ≤ k ∧ ∃ p : ℕ,
    p.Prime ∧ B < p ∧ p ^ 2 ∣ M * (t + 1) - 1 - i) with hbad
  refine ⟨bad, ?_, ?_⟩
  · have hcover : bad ⊆ (Finset.range (k + 1)).biUnion (fun i =>
        P.biUnion (fun p => (Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i))) := by
      intro t ht
      rw [hbad, Finset.mem_filter] at ht
      obtain ⟨htT, i, hik, p, hpp, hBp, hdvd⟩ := ht
      have hpos : 0 < M * (t + 1) - 1 - i := by
        have h1 : 1 + i < M := by omega
        have h2 : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
        omega
      have hle : p ^ 2 ≤ M * T := by
        have h1 : p ^ 2 ≤ M * (t + 1) - 1 - i := Nat.le_of_dvd hpos hdvd
        have h2 : M * (t + 1) - 1 - i ≤ M * T := by
          have h3 : t + 1 ≤ T := Finset.mem_range.mp htT
          have h4 := Nat.mul_le_mul_left M h3
          omega
        omega
      have hps : p ≤ Nat.sqrt (M * T) := Nat.le_sqrt'.mpr hle
      refine Finset.mem_biUnion.mpr ⟨i, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · refine Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩
        · rw [hP]
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hpp, hBp⟩
        · exact Finset.mem_filter.mpr ⟨htT, hdvd⟩
    have hstep1 : ((Finset.range (k + 1)).biUnion (fun i =>
        P.biUnion (fun p => (Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)))).card
        ≤ ∑ i ∈ Finset.range (k + 1), ∑ p ∈ P,
            ((Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)).card := by
      refine le_trans Finset.card_biUnion_le ?_
      exact Finset.sum_le_sum (fun i _ => Finset.card_biUnion_le)
    have hnat : (∑ p ∈ P, T / (p ^ 2)) ≤ T / B := by
      have hBpos : 0 < B := by omega
      have hcast : ((∑ p ∈ P, T / (p ^ 2) : ℕ) : ℚ) ≤ (T : ℚ) / (B : ℚ) := by
        have h1 : ((∑ p ∈ P, T / (p ^ 2) : ℕ) : ℚ) ≤ ∑ p ∈ P, (T : ℚ) / (p : ℚ) ^ 2 := by
          push_cast
          refine Finset.sum_le_sum (fun p _ => ?_)
          exact Nat.cast_div_le
        have h2 : (∑ p ∈ P, (T : ℚ) / (p : ℚ) ^ 2)
            = (T : ℚ) * (∑ p ∈ P, (1 : ℚ) / (p : ℚ) ^ 2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun p _ => by ring)
        have h3 : (∑ p ∈ P, (1 : ℚ) / (p : ℚ) ^ 2) ≤ 1 / (B : ℚ) := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
            (sum_primes_inv_sq_le B (Nat.sqrt (M * T)) hBpos)
          · intro p hp
            rw [hP] at hp
            obtain ⟨hpI, hpp, hBp⟩ := Finset.mem_filter.mp hp
            have h1 := (Finset.mem_Ico.mp hpI).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp, hBp⟩
          · intro p _ _; positivity
        calc ((∑ p ∈ P, T / (p ^ 2) : ℕ) : ℚ) ≤ ∑ p ∈ P, (T : ℚ) / (p : ℚ) ^ 2 := h1
          _ = (T : ℚ) * (∑ p ∈ P, (1 : ℚ) / (p : ℚ) ^ 2) := h2
          _ ≤ (T : ℚ) * (1 / (B : ℚ)) := by
              have hT : (0 : ℚ) ≤ (T : ℚ) := by positivity
              exact mul_le_mul_of_nonneg_left h3 hT
          _ = (T : ℚ) / (B : ℚ) := by ring
      rw [Nat.le_div_iff_mul_le hBpos]
      have hBq : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hBpos
      have h2 : ((∑ p ∈ P, T / (p ^ 2) : ℕ) : ℚ) * (B : ℚ) ≤ (T : ℚ) := by
        calc ((∑ p ∈ P, T / (p ^ 2) : ℕ) : ℚ) * (B : ℚ)
            ≤ ((T : ℚ) / (B : ℚ)) * (B : ℚ) :=
              mul_le_mul_of_nonneg_right hcast (le_of_lt hBq)
          _ = (T : ℚ) := by field_simp
      exact_mod_cast h2
    have hslice : ∀ i ∈ Finset.range (k + 1), (∑ p ∈ P,
        ((Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)).card)
        ≤ T / B + Nat.sqrt (M * T) := by
      intro i hi
      have hik : i ≤ k := by
        have := Finset.mem_range.mp hi
        omega
      have hstep : ∀ p ∈ P, ((Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)).card
          ≤ T / (p ^ 2) + 1 := by
        intro p hp
        rw [hP] at hp
        obtain ⟨hpI, hpp, hBp⟩ := Finset.mem_filter.mp hp
        by_cases hemp : ((Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)) = ∅
        · rw [hemp]; simp
        · obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          obtain ⟨ht0T, hdvd0⟩ := Finset.mem_filter.mp ht0
          have hpos0 : 0 < M * (t0 + 1) - 1 - i := by
            have h1 : 1 + i < M := by omega
            have h2 : M ≤ M * (t0 + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t0)
            omega
          have hMp : ¬ p ∣ M := by
            intro hdvdM
            have h1 : p ∣ M * (t0 + 1) := dvd_mul_of_dvd_left hdvdM _
            have h2 : p ∣ p ^ 2 := dvd_pow_self p (by norm_num : 2 ≠ 0)
            have h3 : p ∣ M * (t0 + 1) - 1 - i := dvd_trans h2 hdvd0
            have h4 : p ∣ M * (t0 + 1) - (M * (t0 + 1) - 1 - i) := Nat.dvd_sub h1 h3
            have h5 : M * (t0 + 1) - (M * (t0 + 1) - 1 - i) = 1 + i := by omega
            rw [h5] at h4
            have h6 := Nat.le_of_dvd (by omega : 0 < 1 + i) h4
            have h7 : 1 + i ≤ k + 1 := by omega
            omega
          exact card_sq_dvd_le hpp (by omega) hMp
      have hcardP : P.card ≤ Nat.sqrt (M * T) := by
        rw [hP]; exact card_primes_le_sqrt B M T
      calc (∑ p ∈ P, ((Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)).card)
          ≤ ∑ p ∈ P, (T / (p ^ 2) + 1) := Finset.sum_le_sum hstep
        _ = (∑ p ∈ P, T / (p ^ 2)) + P.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ T / B + Nat.sqrt (M * T) := Nat.add_le_add hnat hcardP
    have hfinal : bad.card ≤ ∑ i ∈ Finset.range (k + 1), (T / B + Nat.sqrt (M * T)) := by
      calc bad.card ≤ ((Finset.range (k + 1)).biUnion (fun i =>
            P.biUnion (fun p => (Finset.range T).filter
              (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)))).card := Finset.card_le_card hcover
        _ ≤ _ := hstep1
        _ ≤ _ := Finset.sum_le_sum hslice
    calc bad.card ≤ ∑ i ∈ Finset.range (k + 1), (T / B + Nat.sqrt (M * T)) := hfinal
      _ = (k + 1) * (T / B + Nat.sqrt (M * T)) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) := Nat.mul_le_mul_left _ (by omega)
  · intro t htT i hik p hpp hBp hdvd
    rw [hbad]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htT, ⟨i, hik, p, hpp, hBp, hdvd⟩⟩

end OMA.R_Erdos396_erdos_396_R11_H2_R4_H1

/-- The step, at the reduction's own type. -/
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11_H2_R4.H1 :=
  OMA.R_Erdos396_erdos_396_R11_H2_R4_H1.H1
