import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R2
import Mathlib.Tactic

/-!
Erdos 396, step `R3.H2.R2.H2.R1.H2.R1.H2.R2.H3`.

If a high power `p^L` divides `n + 1`, then for every `j ≤ L` the residue `n mod p^j` is `p^j - 1`,
so `2 * (n mod p^j) = 2 * (p^j - 1) ≥ p^j` for `p ≥ 2`: the unit base-`p^j` digit of `n` is the
largest possible one, which is exactly the carry condition at level `j`.
-/

namespace OMA.Erdos396PowMod

/-- `n + 1 ≡ 0 (mod m)` forces `n % m = m - 1` when `0 < m`. -/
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

/-- The step: a high `p`-power dividing `n + 1` puts every lower level into the carry regime. -/
theorem pow_le_two_mul_mod (n p L : ℕ) (hp : p.Prime) (hn : 0 < n) (hdvd : p ^ L ∣ n + 1)
    (j : ℕ) (hj : j ∈ Finset.Icc 1 L) : p ^ j ≤ 2 * (n % p ^ j) := by
  obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
  have hjdvd : p ^ j ∣ n + 1 := dvd_trans (pow_dvd_pow p hjL) hdvd
  have hm : 1 < p ^ j := by
    have h2 : 2 ≤ p ^ j := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
    omega
  have hmod : n % p ^ j = p ^ j - 1 := mod_eq_pred_of_dvd_succ hm hjdvd
  rw [hmod]
  omega

end OMA.Erdos396PowMod

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R2.H3 :=
  fun n p L hp hn hdvd j hj => OMA.Erdos396PowMod.pow_le_two_mul_mod n p L hp hn hdvd j hj
