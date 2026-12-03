import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1

-- Step LanderParkinSelfridge.lander_parkin_selfridge.R1.H2.R1.H1: hypothesis H1 of reduction
-- LanderParkinSelfridge.lander_parkin_selfridge.R1.H2.R1
--
-- H1 is the primitive reduction for Lander–Parkin–Selfridge: assuming the non-existence bound for
-- *primitive* tuples (no prime divides every entry on both sides, `n ≤ m`, `n + m < k`), derive the
-- general bound `∑ x_i^k = ∑ y_j^k ⇒ k ≤ n + m`.  Proof: in the contrapositive, divide x and y by
-- the common factor `g = gcd (gcd x) (gcd y)`; the divided tuples are primitive (otherwise a prime
-- `p` dividing all of them would give `p * g ∣ g`), positive, pairwise distinct across the two
-- sides, and the power-sum equality survives after cancelling `g^k`.  Then apply the hypothesis to
-- the divided tuples, using the left-right symmetry when `m ≤ n`.

open scoped BigOperators

theorem OMA.solution :
    OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1.H1 := by
  intro hstrong k n m x y hk hn hm hx hy hne hsum
  by_contra hcon
  push_neg at hcon
  -- common factor of all entries
  set gx : ℕ := (Finset.univ : Finset (Fin n)).gcd x with hgxdef
  set gy : ℕ := (Finset.univ : Finset (Fin m)).gcd y with hgydef
  set g : ℕ := Nat.gcd gx gy with hgdef
  have hgx_dvd : ∀ i, gx ∣ x i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have hgy_dvd : ∀ j, gy ∣ y j := fun j => Finset.gcd_dvd (Finset.mem_univ j)
  have hg_dvd_gx : g ∣ gx := by rw [hgdef]; exact Nat.gcd_dvd_left gx gy
  have hg_dvd_gy : g ∣ gy := by rw [hgdef]; exact Nat.gcd_dvd_right gx gy
  have hgdvd_x : ∀ i, g ∣ x i := fun i => hg_dvd_gx.trans (hgx_dvd i)
  have hgdvd_y : ∀ j, g ∣ y j := fun j => hg_dvd_gy.trans (hgy_dvd j)
  -- the common factor is positive
  have hn0 : 0 < n := hn
  have hm0 : 0 < m := hm
  have hgx0 : gx ≠ 0 := by
    intro h0
    rw [hgxdef] at h0
    have hx0 := (Finset.gcd_eq_zero_iff.mp h0) ⟨0, hn0⟩ (Finset.mem_univ _)
    exact absurd hx0 (ne_of_gt (hx ⟨0, hn0⟩))
  have hgy0 : gy ≠ 0 := by
    intro h0
    rw [hgydef] at h0
    have hy0 := (Finset.gcd_eq_zero_iff.mp h0) ⟨0, hm0⟩ (Finset.mem_univ _)
    exact absurd hy0 (ne_of_gt (hy ⟨0, hm0⟩))
  have hgpos : 0 < g := by
    have hgne : g ≠ 0 := by
      intro h0
      obtain ⟨c, hc⟩ := hg_dvd_gx
      rw [h0, Nat.zero_mul] at hc
      exact hgx0 hc
    exact Nat.pos_of_ne_zero hgne
  -- positivity after division
  have hxpos : ∀ i, 0 < x i / g := fun i =>
    Nat.div_pos (Nat.le_of_dvd (hx i) (hgdvd_x i)) hgpos
  have hypos : ∀ j, 0 < y j / g := fun j =>
    Nat.div_pos (Nat.le_of_dvd (hy j) (hgdvd_y j)) hgpos
  -- distinctness survives
  have hxyid : ∀ i, x i = g * (x i / g) := fun i => (Nat.mul_div_cancel' (hgdvd_x i)).symm
  have hyyid : ∀ j, y j = g * (y j / g) := fun j => (Nat.mul_div_cancel' (hgdvd_y j)).symm
  have hne' : ∀ i j, x i / g ≠ y j / g := by
    intro i j hij
    exact hne i j (by rw [hxyid i, hyyid j, hij])
  -- the power-sum equality survives
  have hsum' : ∑ i, (x i / g) ^ k = ∑ j, (y j / g) ^ k := by
    have hxpow : ∀ i, x i ^ k = g ^ k * (x i / g) ^ k := by
      intro i
      calc x i ^ k = (g * (x i / g)) ^ k := congrArg (fun t => t ^ k) (hxyid i)
        _ = g ^ k * (x i / g) ^ k := Nat.mul_pow _ _ _
    have hypow : ∀ j, y j ^ k = g ^ k * (y j / g) ^ k := by
      intro j
      calc y j ^ k = (g * (y j / g)) ^ k := congrArg (fun t => t ^ k) (hyyid j)
        _ = g ^ k * (y j / g) ^ k := Nat.mul_pow _ _ _
    rw [Finset.sum_congr rfl (fun i _ => hxpow i),
      Finset.sum_congr rfl (fun j _ => hypow j)] at hsum
    rw [← Finset.mul_sum (s := Finset.univ) (f := fun i => (x i / g) ^ k) (a := g ^ k),
      ← Finset.mul_sum (s := Finset.univ) (f := fun j => (y j / g) ^ k) (a := g ^ k)] at hsum
    exact Nat.mul_left_cancel (Nat.pow_pos hgpos) hsum
  -- the divided tuples are primitive
  have hprim : ∀ p : ℕ, p.Prime → (∃ i, ¬ p ∣ x i / g) ∨ (∃ j, ¬ p ∣ y j / g) := by
    intro p hp
    by_contra hc
    push_neg at hc
    obtain ⟨hcx, hcy⟩ := hc
    have hpgx : p * g ∣ gx := by
      rw [hgxdef]
      apply Finset.dvd_gcd
      intro i _
      obtain ⟨c, hc⟩ := hcx i
      refine ⟨c, ?_⟩
      calc x i = g * (x i / g) := hxyid i
        _ = g * (p * c) := by rw [hc]
        _ = (p * g) * c := by ring
    have hpgy : p * g ∣ gy := by
      rw [hgydef]
      apply Finset.dvd_gcd
      intro j _
      obtain ⟨c, hc⟩ := hcy j
      refine ⟨c, ?_⟩
      calc y j = g * (y j / g) := hyyid j
        _ = g * (p * c) := by rw [hc]
        _ = (p * g) * c := by ring
    have hpg : p * g ∣ g := by
      rw [hgdef]
      exact Nat.dvd_gcd hpgx hpgy
    have hle : p * g ≤ g := Nat.le_of_dvd hgpos hpg
    have hge : 2 * g ≤ p * g := Nat.mul_le_mul_right g hp.two_le
    omega
  -- apply the hypothesis, using the n/m symmetry
  rcases le_total n m with hnm | hmn
  · exact (hstrong k n m (fun i => x i / g) (fun j => y j / g) hk hn0 hnm hcon
      hxpos hypos hne' hprim) hsum'
  · refine (hstrong k m n (fun j => y j / g) (fun i => x i / g) hk hm0 hmn
      (by omega : m + n < k) hypos hxpos ?_ ?_) hsum'.symm
    · intro j i hji
      exact hne' i j hji.symm
    · intro p hp
      rcases hprim p hp with h | h
      · exact Or.inr h
      · exact Or.inl h
