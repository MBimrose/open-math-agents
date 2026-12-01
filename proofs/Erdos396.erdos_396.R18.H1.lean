import OMAReductions.R_Erdos396_erdos_396_R18
import Mathlib.Tactic

/-!
Erdos 396, step `R18.H1`, two pieces:

1. `n! * C(2n,n) = 2^n * (1 * 3 * ... * (2n-1))` — the odd double factorial form. Proved by
   induction on `n` from `Nat.succ_mul_centralBinom_succ` (the ratio `C(2n+2,n+1)/C(2n,n)`).
2. `2^B ∣ n + 1 → 2^B ∣ C(2n,n)` — in base 2, `n ≡ -1 (mod 2^B)` means the lowest `B` bits of `n`
   are all `1`, so doubling `n` carries at each of those `B` positions, and Kummer's theorem gives
   `v_2(C(2n,n)) ≥ B`.
-/

namespace OMA.Erdos396R18

open Finset

/-- The odd double factorial identity for the central binomial coefficient. -/
theorem factorial_mul_centralBinom (n : ℕ) :
    n.factorial * n.centralBinom = 2 ^ n * ∏ j ∈ Finset.range n, (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsucc : (n + 1) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom :=
      Nat.succ_mul_centralBinom_succ n
    calc (n + 1).factorial * (n + 1).centralBinom
        = n.factorial * ((n + 1) * (n + 1).centralBinom) := by
          rw [Nat.factorial_succ]; ring
      _ = n.factorial * (2 * (2 * n + 1) * n.centralBinom) := by rw [hsucc]
      _ = 2 * (2 * n + 1) * (n.factorial * n.centralBinom) := by ring
      _ = 2 * (2 * n + 1) * (2 ^ n * ∏ j ∈ Finset.range n, (2 * j + 1)) := by rw [ih]
      _ = 2 ^ (n + 1) * ∏ j ∈ Finset.range (n + 1), (2 * j + 1) := by
          rw [Finset.prod_range_succ, pow_succ]
          ring

/-- `n + 1 ≡ 0 (mod m)` forces `n % m = m - 1`. -/
theorem mod_eq_pred_of_dvd_succ {n m : ℕ} (hm : 1 < m) (h : m ∣ n + 1) : n % m = m - 1 := by
  have hzero : (n + 1) % m = 0 := Nat.mod_eq_zero_of_dvd h
  have hcong : (n % m + 1) % m = 0 := by
    rw [← hzero, Nat.add_mod]
    simp [Nat.mod_eq_of_lt hm]
  have ha_pos : 0 < n % m + 1 := Nat.succ_pos _
  have ha_le : n % m + 1 ≤ m := by
    have hlt : n % m < m := Nat.mod_lt n (by omega)
    omega
  have hm_dvd : m ∣ n % m + 1 := Nat.dvd_of_mod_eq_zero hcong
  have ha_ge : m ≤ n % m + 1 := Nat.le_of_dvd ha_pos hm_dvd
  omega

/-- Kummer's theorem at `p = 2` for `C(2n,n)`. -/
theorem padicValNat_two_centralBinom (n b : ℕ) (hb : Nat.log 2 (n + n) < b) :
    padicValNat 2 n.centralBinom
      = ((Finset.Ico 1 b).filter (fun j => 2 ^ j ≤ n % 2 ^ j + n % 2 ^ j)).card := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact padicValNat_choose' (p := 2) (n := n) (k := n) (b := b) hb

/-- `2^B ∣ n + 1` forces `2^B ∣ centralBinom n`. -/
theorem pow_two_dvd_centralBinom (B n : ℕ) (h : 2 ^ B ∣ n + 1) : 2 ^ B ∣ n.centralBinom := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · exact one_dvd _
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [Nat.add_zero] at h
      have : 2 ^ B ≤ 1 := Nat.le_of_dvd (by norm_num) h
      have : 2 ≤ 2 ^ B := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
      omega
    · exact hpos
  -- every level `j ∈ [1,B]` is a carry position
  have hpow_two : ∀ j : ℕ, 1 ≤ j → 2 ≤ 2 ^ j := by
    intro j hj
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have hmem : ∀ j ∈ Finset.Ico 1 (B + 1), 2 ^ j ≤ n % 2 ^ j + n % 2 ^ j := by
    intro j hj
    obtain ⟨hj1, hjB⟩ := Finset.mem_Ico.mp hj
    have hjj : 2 ^ j ∣ 2 ^ B := by
      obtain ⟨c, hc⟩ : ∃ c, B = j + c := ⟨B - j, by omega⟩
      refine ⟨2 ^ c, ?_⟩
      rw [hc, pow_add]
    have hjdvd : 2 ^ j ∣ n + 1 := dvd_trans hjj h
    have hm2 : 1 < 2 ^ j := by
      have := hpow_two j hj1
      omega
    have hmod : n % 2 ^ j = 2 ^ j - 1 := mod_eq_pred_of_dvd_succ hm2 hjdvd
    rw [hmod]
    have := hpow_two j hj1
    omega
  -- `B ≤ log 2 (2n)`, so `[1, B+1) ⊆ [1, log 2 (2n) + 2)`
  have hbound : B < Nat.log 2 (n + n) + 2 := by
    have h2B : 2 ^ B ≤ n + 1 := Nat.le_of_dvd (by omega) h
    have h2n : n + 1 ≤ n + n := by omega
    have hlog : B ≤ Nat.log 2 (n + n) :=
      Nat.le_log_of_pow_le (b := 2) (x := B) (y := n + n) (by norm_num) (le_trans h2B h2n)
    omega
  have hcard : B ≤ ((Finset.Ico 1 (Nat.log 2 (n + n) + 2)).filter
      (fun j => 2 ^ j ≤ n % 2 ^ j + n % 2 ^ j)).card := by
    have hsub : Finset.Ico 1 (B + 1) ⊆ (Finset.Ico 1 (Nat.log 2 (n + n) + 2)).filter
        (fun j => 2 ^ j ≤ n % 2 ^ j + n % 2 ^ j) := by
      intro j hj
      obtain ⟨hj1, hjB⟩ := Finset.mem_Ico.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, hmem j hj⟩
    have h1 : (Finset.Ico 1 (B + 1)).card = B := by
      rw [Nat.card_Ico]
      omega
    have h2 := Finset.card_le_card hsub
    rw [h1] at h2
    exact h2
  have hv : B ≤ padicValNat 2 n.centralBinom := by
    rw [padicValNat_two_centralBinom n (Nat.log 2 (n + n) + 2) (by omega)]
    exact hcard
  have := (padicValNat_dvd_iff_le (p := 2) (a := n.centralBinom) (n := B)
    (Nat.centralBinom_ne_zero n)).mpr hv
  simpa using this

end OMA.Erdos396R18

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R18.H1 :=
  ⟨fun n => OMA.Erdos396R18.factorial_mul_centralBinom n,
   fun B n h => OMA.Erdos396R18.pow_two_dvd_centralBinom B n h⟩
