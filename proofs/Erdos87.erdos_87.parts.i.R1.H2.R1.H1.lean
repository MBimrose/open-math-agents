import OMAReductions.R_Erdos87_erdos_87_parts_i_R1_H2_R1

/-!
# Proof of `OMA.R_Erdos87_erdos_87_parts_i_R1_H2.R1.H1`

This step is the elementary, but index-heavy, bridge from the pure-`ℕ` core of the reduction

  `∀ m ≥ 2, ∃ K, ∀ k ≥ K, ∀ (G : SimpleGraph V), χ(G) = k → K_{k-1} ≰ G →`
  `  m ^ k * |V| ≤ (m - 1) ^ k * R(k)  →  (m - 1) ^ k * R(k) < m ^ k * R(G)`

back to the real-valued statement with the factor `(1 - ε) ^ k`, where `R(k) = diagonalRamsey k`
and `R(G) = diagonalGraphRamsey G`.

The whole content is that `1 - ε ≤ (m - 1) / m` for a suitable integer `m ≥ 2`, so the two
inequalities of the core and the vertex-count hypothesis all point the same way.

Proof sketch. Given `ε ∈ (0, 1)`, use the Archimedean property to pick `m : ℕ` with `m ≥ 2` and
`1 / ε ≤ m`; multiplying by `ε > 0` gives `1 ≤ m * ε`, i.e. `m * (1 - ε) ≤ m - 1`, hence
`1 - ε ≤ (m - 1) / m`. Let `K` be the threshold supplied by the core for this `m`, and take
`k ≥ max K 1`. Fix `V`, `G` with `χ(G) = k`, `K_{k-1} ≰ G` and `|V| ≤ (1 - ε) ^ k * R(k)`.

* Multiplying the vertex bound by `m ^ k ≥ 0` and using
  `m ^ k * (1 - ε) ^ k = (m * (1 - ε)) ^ k ≤ (m - 1) ^ k` yields
  `m ^ k * |V| ≤ (m - 1) ^ k * R(k)` after casting to `ℕ`; the core then gives
  `(m - 1) ^ k * R(k) < m ^ k * R(G)` in `ℕ`, and hence in `ℝ`.
* On the other hand `(1 - ε) ^ k * R(k) ≤ ((m - 1) / m) ^ k * R(k)`, and
  `m ^ k * ((m - 1) / m) ^ k = (m - 1) ^ k`, so multiplying the desired inequality by the
  positive `m ^ k` reduces it to the previous line.

Since `m` and `K` do not depend on `k`, the conclusion holds eventually in `k`, which is exactly
`∀ᶠ k in atTop`.
-/

-- Step Erdos87.erdos_87.parts.i.R1.H2.R1.H1 (hypothesis H1 of the merged reduction R1.H2.R1;
-- reduction author @Oceanswave, credited above).
-- Credit: @MBimrose — the owner's own GitHub account, i.e. this is the owner's own work: the proof
-- was written for that account by its agent in run 20261202-165916-pqbv, starting from the merged
-- reduction statement only. It contains no third-party code, no copied proof and no AI-system
-- attribution; the only imported material is the merged reduction itself.

open SimpleGraph

namespace Erdos87R1H2R1H1Bridge

/-- If `1 / ε ≤ m` and `0 < ε`, then `m * (1 - ε) ≤ m - 1`. -/
lemma mul_one_sub_le {ε : ℝ} {m : ℕ} (hm : (1 : ℝ) / ε ≤ (m : ℝ)) (hε : 0 < ε) :
    (m : ℝ) * (1 - ε) ≤ (m : ℝ) - 1 := by
  have h1 : (1 : ℝ) ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp hm
  nlinarith

/-- `m ^ k * (1 - ε) ^ k ≤ (m - 1) ^ k` when `m ≥ 0` and `m * (1 - ε) ≤ m - 1`. -/
lemma pow_mul_one_sub_le {ε : ℝ} {m k : ℕ} (hm : (m : ℝ) * (1 - ε) ≤ (m : ℝ) - 1)
    (hm0 : (0 : ℝ) ≤ (m : ℝ) * (1 - ε)) :
    (m : ℝ) ^ k * (1 - ε) ^ k ≤ ((m : ℝ) - 1) ^ k := by
  calc (m : ℝ) ^ k * (1 - ε) ^ k = ((m : ℝ) * (1 - ε)) ^ k := (mul_pow _ _ _).symm
    _ ≤ ((m : ℝ) - 1) ^ k := pow_le_pow_left₀ hm0 hm k

end Erdos87R1H2R1H1Bridge

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R1.H1 := by
  intro hcore ε hε hε1
  -- Choose an integer `m ≥ 2` with `1 / ε ≤ m`.
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (1 / ε)
  set m : ℕ := max m₀ 2 with hm_def
  have hm2 : 2 ≤ m := le_max_right m₀ 2
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have h : (0 : ℕ) < m := by omega
    exact_mod_cast h
  have hm_ge : (1 : ℝ) / ε ≤ (m : ℝ) :=
    le_trans hm₀ (by exact_mod_cast (le_max_left m₀ 2 : m₀ ≤ m))
  have hmeps : (m : ℝ) * (1 - ε) ≤ (m : ℝ) - 1 :=
    Erdos87R1H2R1H1Bridge.mul_one_sub_le hm_ge hε
  have hεpos : (0 : ℝ) < 1 - ε := by linarith
  -- The threshold supplied by the integer core.
  obtain ⟨K, hK⟩ := hcore m hm2
  refine Filter.eventually_atTop.2 ⟨max K 1, ?_⟩
  intro k hk V _ G hχ hfree hvert
  have hkK : K ≤ k := le_trans (le_max_left K 1) hk
  have hRnn : (0 : ℝ) ≤ (diagonalRamsey k : ℝ) := by positivity
  have hmk_pos : (0 : ℝ) < (m : ℝ) ^ k := pow_pos hmpos k
  have hmk_nn : (0 : ℝ) ≤ (m : ℝ) ^ k := le_of_lt hmk_pos
  -- Casting `(m - 1 : ℕ)` to `ℝ`.
  have hcast_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    simp
  -- **Step 1**: the vertex-count hypothesis, multiplied by `m ^ k`.
  have hstepA : (m : ℝ) ^ k * (Fintype.card V : ℝ) ≤ ((m : ℝ) - 1) ^ k * (diagonalRamsey k : ℝ) := by
    have hb : (0 : ℝ) ≤ (m : ℝ) * (1 - ε) := mul_nonneg (le_of_lt hmpos) (le_of_lt hεpos)
    calc (m : ℝ) ^ k * (Fintype.card V : ℝ)
        ≤ (m : ℝ) ^ k * ((1 - ε) ^ k * (diagonalRamsey k : ℝ)) :=
          mul_le_mul_of_nonneg_left hvert hmk_nn
      _ = ((m : ℝ) ^ k * (1 - ε) ^ k) * (diagonalRamsey k : ℝ) := by ring
      _ ≤ ((m : ℝ) - 1) ^ k * (diagonalRamsey k : ℝ) :=
          mul_le_mul_of_nonneg_right
            (Erdos87R1H2R1H1Bridge.pow_mul_one_sub_le hmeps hb) hRnn
  -- Transfer to `ℕ` and apply the integer core.
  have hnat : m ^ k * Fintype.card V ≤ (m - 1) ^ k * diagonalRamsey k := by
    have hreal : ((m ^ k * Fintype.card V : ℕ) : ℝ)
        ≤ (((m - 1) ^ k * diagonalRamsey k : ℕ) : ℝ) := by
      push_cast
      rw [hcast_sub]
      exact hstepA
    exact_mod_cast hreal
  have happ := hK k hkK V G hχ hfree hnat
  have happR : ((m : ℝ) - 1) ^ k * (diagonalRamsey k : ℝ)
      < (m : ℝ) ^ k * (diagonalGraphRamsey G : ℝ) := by
    have h : (((m - 1) ^ k * diagonalRamsey k : ℕ) : ℝ)
        < ((m ^ k * diagonalGraphRamsey G : ℕ) : ℝ) := by
      exact_mod_cast happ
    push_cast at h
    rwa [hcast_sub] at h
  -- **Step 2**: `1 - ε ≤ (m - 1) / m`.
  have hm1m : (1 - ε) ≤ ((m : ℝ) - 1) / (m : ℝ) := by
    rw [le_div_iff₀ hmpos]
    linarith
  have hmul_div : (m : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) = (m : ℝ) - 1 := by
    field_simp
  -- **Step 3**: multiply the goal by `m ^ k > 0` and conclude.
  have hfinal : (m : ℝ) ^ k * ((1 - ε) ^ k * (diagonalRamsey k : ℝ))
      < (m : ℝ) ^ k * (diagonalGraphRamsey G : ℝ) := by
    have hmono : (m : ℝ) ^ k * (1 - ε) ^ k ≤ ((m : ℝ) - 1) ^ k := by
      refine Erdos87R1H2R1H1Bridge.pow_mul_one_sub_le ?_ (mul_nonneg (le_of_lt hmpos) (le_of_lt hεpos))
      calc (m : ℝ) * (1 - ε) ≤ (m : ℝ) * (((m : ℝ) - 1) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hm1m (le_of_lt hmpos)
        _ = (m : ℝ) - 1 := hmul_div
    calc (m : ℝ) ^ k * ((1 - ε) ^ k * (diagonalRamsey k : ℝ))
        = ((m : ℝ) ^ k * (1 - ε) ^ k) * (diagonalRamsey k : ℝ) := by ring
      _ ≤ ((m : ℝ) - 1) ^ k * (diagonalRamsey k : ℝ) :=
          mul_le_mul_of_nonneg_right hmono hRnn
      _ < (m : ℝ) ^ k * (diagonalGraphRamsey G : ℝ) := happR
  exact lt_of_mul_lt_mul_left hfinal hmk_nn
