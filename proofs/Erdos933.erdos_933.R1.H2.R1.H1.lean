import OMAReductions.R_Erdos933_erdos_933_R1_H2_R1

-- Step Erdos933.erdos_933.R1.H2.R1.H1: hypothesis H1 of reduction Erdos933.erdos_933.R1.H2.R1
-- Proof: floor C plus the discrete/continuous logarithm sandwich. Given the pure-Nat
-- amplification, the real amplification follows; no open input is used.

namespace Erdos933Bridge

open Filter

/-- `Nat.log 3 n ≤ Real.log n` for `n ≠ 0`: `3 ^ log3 n ≤ n`, then compare logarithms
using `Real.log 3 > 1`. -/
lemma log3_le_log {n : ℕ} (hn : n ≠ 0) : (Nat.log 3 n : ℝ) ≤ Real.log (n : ℝ) := by
  have h3 : 3 ^ Nat.log 3 n ≤ n := Nat.pow_log_le_self 3 hn
  have h3' : ((3 : ℝ) ^ (Nat.log 3 n)) ≤ (n : ℝ) := by exact_mod_cast h3
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (Nat.log 3 n) := by positivity
  have hle : Real.log ((3 : ℝ) ^ (Nat.log 3 n)) ≤ Real.log (n : ℝ) := Real.log_le_log hpos h3'
  rw [Real.log_pow] at hle
  have hlog3 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hm : (0 : ℝ) ≤ (Nat.log 3 n : ℝ) := by positivity
  nlinarith

/-- `Real.log n ≤ Nat.log 2 n + 1` for `n ≠ 0`: `n < 2 ^ (log2 n + 1)`, then `log 2 < 1`. -/
lemma log_le_log2_succ {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) :=
    (Nat.log_lt_iff_lt_pow (by norm_num) hn).1 (Nat.lt_succ_self _)
  have hlt' : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have hle : Real.log (n : ℝ) < Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
    Real.log_lt_log hpos hlt'
  rw [Real.log_pow] at hle
  push_cast at hle
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hk : (0 : ℝ) < (Nat.log 2 n : ℝ) + 1 := by positivity
  have hmul : ((Nat.log 2 n : ℝ) + 1) * Real.log 2 < ((Nat.log 2 n : ℝ) + 1) * 1 :=
    mul_lt_mul_of_pos_left hlog2 hk
  nlinarith [hle, hmul]

end Erdos933Bridge

theorem OMA.solution : OMA.R_Erdos933_erdos_933_R1_H2_R1.H1 := by
  intro hN C hC hInf
  have hMC : ((Nat.floor C : ℕ) : ℝ) ≤ C := Nat.floor_le hC.le
  have hClt : C < ((Nat.floor C : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one C
  have hnat : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      Nat.floor C * n * Nat.log 3 n < 2 ^ Erdos933.k n * 3 ^ Erdos933.l n := by
    intro N
    obtain ⟨n, hnmem, hnN⟩ := hInf.exists_gt (max N 2)
    have hn0 : n ≠ 0 := by omega
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
    have hmul1 : ((Nat.floor C : ℕ) : ℝ) * (Nat.log 3 n : ℝ) ≤ C * Real.log (n : ℝ) :=
      mul_le_mul hMC (Erdos933Bridge.log3_le_log hn0) (by positivity) hC.le
    have h1 : ((Nat.floor C * n * Nat.log 3 n : ℕ) : ℝ) ≤ C * (n : ℝ) * Real.log (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hmul1 hnR.le
      push_cast
      nlinarith [hm]
    refine ⟨n, by omega, ?_⟩
    have hcast : ((Nat.floor C * n * Nat.log 3 n : ℕ) : ℝ) <
        ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) := lt_of_le_of_lt h1 hnmem
    exact_mod_cast hcast
  have hres := hN (Nat.floor C) hnat
  refine Set.infinite_iff_exists_gt.mpr ?_
  intro a
  obtain ⟨n, hnN, hnlt⟩ := hres (max a 2 + 1)
  have hn0 : n ≠ 0 := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
  have hlogpos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hcastlt : (((Nat.floor C + 2) * n * (Nat.log 2 n + 1) : ℕ) : ℝ) <
      ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) := by exact_mod_cast hnlt
  have hC1 : C + 1 < ((Nat.floor C : ℕ) : ℝ) + 2 := by linarith
  have hlog2 := Erdos933Bridge.log_le_log2_succ hn0
  have hstep1 : (C + 1) * Real.log (n : ℝ) <
      (((Nat.floor C : ℕ) : ℝ) + 2) * ((Nat.log 2 n : ℝ) + 1) := by
    have hA : (C + 1) * Real.log (n : ℝ) < (((Nat.floor C : ℕ) : ℝ) + 2) * Real.log (n : ℝ) :=
      mul_lt_mul_of_pos_right hC1 hlogpos
    have hB : (((Nat.floor C : ℕ) : ℝ) + 2) * Real.log (n : ℝ) ≤
        (((Nat.floor C : ℕ) : ℝ) + 2) * ((Nat.log 2 n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    linarith
  have hstep2 : (C + 1) * (n : ℝ) * Real.log (n : ℝ) <
      (((Nat.floor C + 2) * n * (Nat.log 2 n + 1) : ℕ) : ℝ) := by
    have h := mul_lt_mul_of_pos_right hstep1 hnR
    push_cast
    nlinarith [h]
  refine ⟨n, ?_, by omega⟩
  exact lt_of_lt_of_le hstep2 hcastlt.le
