import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2
import Mathlib.Tactic

/-!
# Erdos 396: lifting `p | centralBinom` from the cofactor when `2 i < p`

Target `Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R2.H2` (H2 of the reduction
`R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R2`).

The mathematical content is an exact identity of `p`-adic valuations, valid for `p` prime and
`2 r < p`:

  `v_p(centralBinom (p * k + r)) = v_p(centralBinom k)`.

Indeed the low base-`p` digit of `p * k + r` is `r`, and doubling it does not carry
(`2 r < p`), so the number of carries in `n + n` in base `p` (Kummer's count, i.e.
`v_p(choose (2 n) n)`) is unchanged. We avoid the carry-count formalism and prove it through
factorial valuations instead: from `centralBinom n * n! * n! = (2 n)!` we get

  `v_p(centralBinom n) + 2 * v_p(n!) = v_p((2 n)!)`,

and Legendre in the two one-factor-at-a-time forms gives, for `r < p`,

  `v_p((p * k + r)!) = v_p((p * k)!) = v_p(k!) + k`,
  `v_p((2 * (p * k + r))!) = v_p((p * (2 k) + 2 r)!) = v_p((2 k)!) + 2 k`.

Substituting, the extra `2 k` cancels and the two valuations agree.

The target itself is the special case `r = i`, `k = (n - i) / p`: since `p ∣ n - i` and `i ≤ n`
we have `n = p * ((n - i) / p) + i`, so `v_p(centralBinom n) = v_p(centralBinom ((n - i) / p))`,
and `p ∣ centralBinom ((n - i) / p)` says the common valuation is at least one.
-/

namespace OMA.Erdos396CarryTransfer

/-- `v_p((p * k + r)!) = v_p(k!) + k` for `r < p`: the `r` top factors of `(p*k+r)!` contribute
no `p`, so they can be dropped, and `v_p((p*k)!) = v_p(k!) + k`. -/
lemma padicValNat_factorial_shift (p k r : ℕ) (hp : p.Prime) (hr : r < p) :
    padicValNat p (p * k + r).factorial = padicValNat p k.factorial + k := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [padicValNat_factorial_mul_add k hr, padicValNat_factorial_mul k]

/-- `centralBinom n * n! * n! = (2 n)!`. -/
lemma centralBinom_mul_factorial_sq (n : ℕ) :
    n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
  rw [← Nat.centralBinom_eq_two_mul_choose] at h
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at h
  exact h

/-- `v_p(centralBinom n) + 2 * v_p(n!) = v_p((2 n)!)`. -/
lemma padicValNat_centralBinom_add (p n : ℕ) (hp : p.Prime) :
    padicValNat p n.centralBinom + 2 * padicValNat p n.factorial
      = padicValNat p (2 * n).factorial := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [← centralBinom_mul_factorial_sq n]
  rw [padicValNat.mul
        (mul_ne_zero (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n))
        (Nat.factorial_ne_zero n),
      padicValNat.mul (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n)]
  ring

/-- **Kummer carry transfer, exact form.** For `p` prime and `2 * r < p`,
`v_p(centralBinom (p * k + r)) = v_p(centralBinom k)`: appending the low base-`p` digit `r` with
`2 * r < p` creates no carry in `n + n`, so the number of carries is unchanged. -/
lemma padicValNat_centralBinom_shift (p k r : ℕ) (hp : p.Prime) (hr2 : 2 * r < p) :
    padicValNat p (p * k + r).centralBinom = padicValNat p k.centralBinom := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hr : r < p := by omega
  have hs : padicValNat p (p * k + r).factorial = padicValNat p k.factorial + k :=
    padicValNat_factorial_shift p k r hp hr
  have hs2 : padicValNat p (p * (2 * k) + 2 * r).factorial
      = padicValNat p (2 * k).factorial + 2 * k :=
    padicValNat_factorial_shift p (2 * k) (2 * r) hp (by omega)
  have h2n : 2 * (p * k + r) = p * (2 * k) + 2 * r := by ring
  have e1 : padicValNat p (p * k + r).centralBinom + 2 * padicValNat p (p * k + r).factorial
      = padicValNat p (2 * (p * k + r)).factorial :=
    padicValNat_centralBinom_add p (p * k + r) hp
  rw [h2n, hs2, hs] at e1
  have e2 : padicValNat p k.centralBinom + 2 * padicValNat p k.factorial
      = padicValNat p (2 * k).factorial :=
    padicValNat_centralBinom_add p k hp
  omega

end OMA.Erdos396CarryTransfer

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R2.H2 := by
  intro p n i hp h2i hin hdvd hdiv
  haveI : Fact p.Prime := ⟨hp⟩
  have hn : n = p * ((n - i) / p) + i := by
    have hprod : p * ((n - i) / p) = n - i := Nat.mul_div_cancel' hdvd
    omega
  rw [hn]
  refine dvd_of_one_le_padicValNat ?_
  rw [OMA.Erdos396CarryTransfer.padicValNat_centralBinom_shift p ((n - i) / p) i hp h2i]
  exact one_le_padicValNat_of_dvd (Nat.centralBinom_ne_zero ((n - i) / p)) hdiv
