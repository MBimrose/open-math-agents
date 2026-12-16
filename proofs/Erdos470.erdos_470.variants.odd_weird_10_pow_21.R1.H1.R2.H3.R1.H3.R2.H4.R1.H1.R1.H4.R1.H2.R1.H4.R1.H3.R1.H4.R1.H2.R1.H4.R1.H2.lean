-- Formalizes the proof of Wenjie Fang, *Searching on the boundary of abundance for odd weird numbers*, Theorem 1.1, arXiv:2207.12906 (https://arxiv.org/abs/2207.12906).
import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1
-- Credit: @MBimrose
/-! Clean-room proof of the target leaf `H2` (three box closures at p = 613, 631, 643). -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1


lemma four_amgm_nat (a b c d : Nat) :
    256 * (a * b * c * d) ^ 3 ≤
      (a * b * c + a * b * d + a * c * d + b * c * d) ^ 4 := by
  let A := a * b
  let B := c * d
  let U := c + d
  let V := a + b
  have hE : a * b * c + a * b * d + a * c * d + b * c * d = A * U + B * V := by
    simp only [A, B, U, V]; ring
  have hP : a * b * c * d = A * B := by
    simp only [A, B]; ring
  rw [hE, hP]
  have hU : 4 * B ≤ U ^ 2 := by
    have := four_mul_le_sq_add c d
    simpa [B, U, mul_assoc] using this
  have hV : 4 * A ≤ V ^ 2 := by
    have := four_mul_le_sq_add a b
    simpa [A, V, mul_assoc] using this
  have hXY : 4 * (A * U) * (B * V) ≤ (A * U + B * V) ^ 2 := by
    have := four_mul_le_sq_add (A * U) (B * V)
    simpa [mul_assoc] using this
  have hpow : (4 * (A * U) * (B * V)) ^ 2 ≤ ((A * U + B * V) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (Nat.zero_le _) hXY 2
  have hUV : 16 * A * B ≤ U ^ 2 * V ^ 2 := by
    have hm := Nat.mul_le_mul hV hU
    calc 16 * A * B = (4 * A) * (4 * B) := by ring
      _ ≤ V ^ 2 * U ^ 2 := hm
      _ = U ^ 2 * V ^ 2 := by ring
  calc
    256 * (A * B) ^ 3
        = 16 * (A * B) ^ 2 * (16 * A * B) := by ring
    _ ≤ 16 * (A * B) ^ 2 * (U ^ 2 * V ^ 2) :=
        Nat.mul_le_mul_left (16 * (A * B) ^ 2) hUV
    _ = (4 * (A * U) * (B * V)) ^ 2 := by ring
    _ ≤ ((A * U + B * V) ^ 2) ^ 2 := hpow
    _ = (A * U + B * V) ^ 4 := by ring

lemma sum_le_prod_succ (a b c d : Nat) :
    a * b * c * d + (a * b * c + a * b * d + a * c * d + b * c * d)
      ≤ (a + 1) * (b + 1) * (c + 1) * (d + 1) := by
  have h : (a + 1) * (b + 1) * (c + 1) * (d + 1)
      = a * b * c * d + (a * b * c + a * b * d + a * c * d + b * c * d)
        + (a * b + a * c + a * d + b * c + b * d + c * d + 1 + a + b + c + d) := by
    ring
  rw [h]
  exact Nat.le_add_right _ _

def MeanPair (p Q : Nat) : Prop :=
  (p = 613 ∧ Q = 2806) ∨ (p = 631 ∧ Q = 2786) ∨ (p = 643 ∧ Q = 2773)

lemma mean_lower {p Q a b c d : Nat} (hpQ : MeanPair p Q)
    (ha : p + 2 ≤ a) (hb : p + 2 ≤ b) (hc : p + 2 ≤ c) (hd : p + 2 ≤ d)
    (hprod : 26325 * p * a * b * c * d < 10 ^ 21) :
    26337 * ((p + 1) * (a + 1) * (b + 1) * (c + 1) * (d + 1))
      ≤ 2 * (26325 * p * a * b * c * d) := by
  set R : Nat := (a + 1) * (b + 1) * (c + 1) * (d + 1) with hRdef
  set P : Nat := a * b * c * d with hPdef
  have step : ∀ x : Nat, p + 2 ≤ x → (x + 1) * (p + 2) ≤ x * (p + 3) := by
    intro x hx
    nlinarith
  have h1 := step a ha
  have h2 := step b hb
  have h3 := step c hc
  have h4 := step d hd
  have h12 : (a + 1) * (b + 1) * (p + 2) ^ 2 ≤ a * b * (p + 3) ^ 2 := by
    have hm := Nat.mul_le_mul h1 h2
    calc (a + 1) * (b + 1) * (p + 2) ^ 2
        = (a + 1) * (p + 2) * ((b + 1) * (p + 2)) := by ring
      _ ≤ (a * (p + 3)) * (b * (p + 3)) := hm
      _ = a * b * (p + 3) ^ 2 := by ring
  have h34 : (c + 1) * (d + 1) * (p + 2) ^ 2 ≤ c * d * (p + 3) ^ 2 := by
    have hm := Nat.mul_le_mul h3 h4
    calc (c + 1) * (d + 1) * (p + 2) ^ 2
        = (c + 1) * (p + 2) * ((d + 1) * (p + 2)) := by ring
      _ ≤ (c * (p + 3)) * (d * (p + 3)) := hm
      _ = c * d * (p + 3) ^ 2 := by ring
  have hmul : R * (p + 2) ^ 4 ≤ P * (p + 3) ^ 4 := by
    have hm := Nat.mul_le_mul h12 h34
    calc R * (p + 2) ^ 4
        = ((a + 1) * (b + 1) * (p + 2) ^ 2) *
            ((c + 1) * (d + 1) * (p + 2) ^ 2) := by rw [hRdef]; ring
      _ ≤ (a * b * (p + 3) ^ 2) * (c * d * (p + 3) ^ 2) := hm
      _ = P * (p + 3) ^ 4 := by rw [hPdef]; ring
  have hcoef : 26337 * (p + 1) * (p + 3) ^ 4 ≤ 2 * (26325 * p) * (p + 2) ^ 4 := by
    rcases hpQ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide +kernel
  have hcombine : (26337 * (p + 1) * R) * (p + 2) ^ 4
      ≤ (2 * (26325 * p) * P) * (p + 2) ^ 4 := by
    calc (26337 * (p + 1) * R) * (p + 2) ^ 4
        = 26337 * (p + 1) * (R * (p + 2) ^ 4) := by ring
      _ ≤ 26337 * (p + 1) * (P * (p + 3) ^ 4) := Nat.mul_le_mul_left _ hmul
      _ = P * (26337 * (p + 1) * (p + 3) ^ 4) := by ring
      _ ≤ P * (2 * (26325 * p) * (p + 2) ^ 4) := Nat.mul_le_mul_left P hcoef
      _ = (2 * (26325 * p) * P) * (p + 2) ^ 4 := by ring
  have hpos : 0 < (p + 2) ^ 4 := by positivity
  have hcancel := Nat.le_of_mul_le_mul_right hcombine hpos
  calc 26337 * ((p + 1) * (a + 1) * (b + 1) * (c + 1) * (d + 1))
      = 26337 * (p + 1) * R := by rw [hRdef]; ring
    _ ≤ 2 * (26325 * p) * P := hcancel
    _ = 2 * (26325 * p * a * b * c * d) := by rw [hPdef]; ring

lemma mean_upper {p Q a b c d : Nat} (hpQ : MeanPair p Q)
    (ha : p + 2 ≤ a) (hb : p + 2 ≤ b) (hc : p + 2 ≤ c) (hd : p + 2 ≤ d)
    (hprod : 26325 * p * a * b * c * d < 10 ^ 21) :
    2 * (26325 * p * a * b * c * d) ≤
      52502 * ((p + 1) * (a + 1) * (b + 1) * (c + 1) * (d + 1)) := by
  set P : Nat := a * b * c * d with hPdef
  set R : Nat := (a + 1) * (b + 1) * (c + 1) * (d + 1) with hRdef
  set e3 : Nat := a * b * c + a * b * d + a * c * d + b * c * d with he3def
  have hprod' : 26325 * p * P < 10 ^ 21 := by
    rw [hPdef]
    simpa [mul_assoc] using hprod
  have hp_pos : 0 < p := by
    rcases hpQ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide +kernel
  have hC : P ≤ (10 ^ 21 - 1) / (26325 * p) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos (by norm_num) hp_pos)]
    have hpe : P * (26325 * p) = 26325 * p * P := by ring
    rw [hpe]
    omega
  have hClt : (10 ^ 21 - 1) / (26325 * p) < Q ^ 4 := by
    rcases hpQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  have hP4 : P ≤ Q ^ 4 := le_of_lt (lt_of_le_of_lt hC hClt)
  have hAM : 256 * (a * b * c * d) ^ 3 ≤
      (a * b * c + a * b * d + a * c * d + b * c * d) ^ 4 :=
    four_amgm_nat a b c d
  have hAM' : 256 * P ^ 3 ≤ e3 ^ 4 := by
    simpa [hPdef, he3def, mul_assoc] using hAM
  have hbig : (4 * P) ^ 4 ≤ (Q * e3) ^ 4 := by
    have h2 : 256 * P ^ 3 * P ≤ 256 * P ^ 3 * Q ^ 4 :=
      Nat.mul_le_mul_left (256 * P ^ 3) hP4
    have h3 : 256 * P ^ 3 * Q ^ 4 ≤ e3 ^ 4 * Q ^ 4 :=
      Nat.mul_le_mul_right (Q ^ 4) hAM'
    calc (4 * P) ^ 4 = 256 * P ^ 3 * P := by ring
      _ ≤ 256 * P ^ 3 * Q ^ 4 := h2
      _ ≤ e3 ^ 4 * Q ^ 4 := h3
      _ = (Q * e3) ^ 4 := by ring
  have hQe : 4 * P ≤ Q * e3 :=
    (Nat.pow_le_pow_iff_left (by norm_num : (4 : Nat) ≠ 0)).mp hbig
  have hPR : P + e3 ≤ R := by
    rw [hPdef, hRdef, he3def]
    exact sum_le_prod_succ a b c d
  have hQR : (Q + 4) * P ≤ Q * R := by
    calc (Q + 4) * P = Q * P + 4 * P := by ring
      _ ≤ Q * P + Q * e3 := Nat.add_le_add_left hQe (Q * P)
      _ = Q * (P + e3) := by ring
      _ ≤ Q * R := Nat.mul_le_mul_left Q hPR
  have hcoef : 2 * (26325 * p) * Q ≤ 52502 * (p + 1) * (Q + 4) := by
    rcases hpQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  have hQpos : 0 < Q + 4 := by
    rcases hpQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  have hL : (2 * (26325 * p)) * ((Q + 4) * P) ≤ (2 * (26325 * p)) * (Q * R) :=
    Nat.mul_le_mul_left _ hQR
  have hR2 : (2 * (26325 * p)) * Q * R ≤ (52502 * (p + 1) * (Q + 4)) * R :=
    Nat.mul_le_mul_right R hcoef
  have hcomb : (2 * (26325 * p) * (Q + 4)) * P ≤ (52502 * (p + 1) * (Q + 4)) * R := by
    calc (2 * (26325 * p) * (Q + 4)) * P
        = (2 * (26325 * p)) * ((Q + 4) * P) := by ring
      _ ≤ (2 * (26325 * p)) * (Q * R) := hL
      _ = (2 * (26325 * p)) * Q * R := by ring
      _ ≤ (52502 * (p + 1) * (Q + 4)) * R := hR2
  have hcomb' : (2 * (26325 * p) * P) * (Q + 4) ≤ (52502 * (p + 1) * R) * (Q + 4) := by
    calc (2 * (26325 * p) * P) * (Q + 4)
        = (2 * (26325 * p) * (Q + 4)) * P := by ring
      _ ≤ (52502 * (p + 1) * (Q + 4)) * R := hcomb
      _ = (52502 * (p + 1) * R) * (Q + 4) := by ring
  have hcancel := Nat.le_of_mul_le_mul_right hcomb' hQpos
  calc 2 * (26325 * p * a * b * c * d)
      = 2 * (26325 * p) * P := by rw [hPdef]; ring
    _ ≤ 52502 * (p + 1) * R := hcancel
    _ = 52502 * ((p + 1) * (a + 1) * (b + 1) * (c + 1) * (d + 1)) := by rw [hRdef]; ring

def Covers (m R : Nat) : Prop :=
  ∀ x : Nat, 26337 * R ≤ m + x → m + x ≤ 52502 * R →
    ∃ s : Finset Nat, s ⊆ m.properDivisors ∧ s.sum id = x

def reach : List Nat → Finset Nat
  | [] => {0}
  | d :: ds => reach ds ∪ (reach ds).image (fun z => z + d)

lemma mem_reach_sound : ∀ {l : List Nat} {t : Nat}, l.Nodup → t ∈ reach l →
    ∃ s : Finset Nat, (∀ a ∈ s, a ∈ l) ∧ s.sum id = t := by
  intro l
  induction l with
  | nil =>
    intro t _ ht
    simp only [reach, Finset.mem_singleton] at ht
    subst ht
    exact ⟨∅, by simp, by simp⟩
  | cons d ds ih =>
    intro t hnd ht
    rw [List.nodup_cons] at hnd
    obtain ⟨hdnot, hnd'⟩ := hnd
    rw [reach] at ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨s, hs, hsum⟩ := ih hnd' ht
      refine ⟨s, ?_, hsum⟩
      intro a ha
      exact List.mem_cons_of_mem d (hs a ha)
    · rw [Finset.mem_image] at ht
      obtain ⟨z, hz, hzt⟩ := ht
      obtain ⟨s, hs, hsum⟩ := ih hnd' hz
      have hdnotin : d ∉ s := by
        intro hds
        exact hdnot (hs d hds)
      refine ⟨insert d s, ?_, ?_⟩
      · intro a ha
        rw [Finset.mem_insert] at ha
        rcases ha with rfl | ha
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem d (hs a ha)
      · rw [Finset.sum_insert hdnotin, hsum]
        simp only [id_eq]
        omega

lemma reach_interval_cons {d T : Nat} {acc : List Nat}
    (hcover : ∀ x, 12 ≤ x → x ≤ T → x ∈ reach acc)
    (hd : d + 11 ≤ T) :
    ∀ x, 12 ≤ x → x ≤ T + d → x ∈ reach (d :: acc) := by
  intro x hx12 hxTd
  by_cases hxT : x ≤ T
  · rw [reach, Finset.mem_union]
    exact Or.inl (hcover x hx12 hxT)
  · have hxTlt : T < x := Nat.lt_of_not_ge hxT
    have hxd12 : 12 ≤ x - d := by omega
    have hxdT : x - d ≤ T := by omega
    rw [reach, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨x - d, hcover (x - d) hxd12 hxdT, by omega⟩

def stepOK : List Nat → Nat → Bool
  | [], _ => true
  | d :: ds, T => decide (d + 11 ≤ T) && stepOK ds (T + d)

lemma reach_interval_of_step : ∀ (l : List Nat) (acc : List Nat) (T : Nat),
    (∀ x, 12 ≤ x → x ≤ T → x ∈ reach acc) →
    stepOK l T = true →
    ∀ x, 12 ≤ x → x ≤ T + l.sum → x ∈ reach (l.reverse ++ acc) := by
  intro l
  induction l with
  | nil =>
    intro acc T hcover _ x hx hxle
    simpa using hcover x hx (by simpa using hxle)
  | cons d ds ih =>
    intro acc T hcover hstep x hx hxle
    simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at hstep
    obtain ⟨hd, htail⟩ := hstep
    have hcover' : ∀ y, 12 ≤ y → y ≤ T + d → y ∈ reach (d :: acc) :=
      reach_interval_cons hcover hd
    have hxle' : x ≤ (T + d) + ds.sum := by
      simp only [List.sum_cons] at hxle
      omega
    have h := ih (d :: acc) (T + d) hcover' htail x hx hxle'
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using h

def FIRST : List Nat := [1, 3, 5, 9, 13, 15, 25, 27, 39, 45]
def REST : List Nat := [8775, 5265, 2925, 2025, 1755, 1053, 975, 675, 585, 405, 351, 325, 225, 195, 135, 117, 81, 75, 65]
def RESTasc : List Nat := REST.reverse

lemma first_all :
    (List.range 159).all (fun t => decide (12 + t ∈ reach FIRST)) = true := by
  decide +kernel

lemma first_cover {x : Nat} (h12 : 12 ≤ x) (hx : x ≤ 170) : x ∈ reach FIRST := by
  have hxmem : x - 12 ∈ List.range 159 := by
    rw [List.mem_range]
    omega
  have hb := (List.all_eq_true.mp first_all) (x - 12) hxmem
  have hxeq : 12 + (x - 12) = x := by omega
  have := of_decide_eq_true hb
  rwa [hxeq] at this

lemma base_list_nodup : (REST ++ FIRST).Nodup := by
  decide +kernel

lemma base_list_subset :
    ∀ a ∈ REST ++ FIRST, a ∈ (26325 : Nat).properDivisors := by
  have hb : ((REST ++ FIRST).all (fun a => decide (a ∈ (26325 : Nat).properDivisors))) = true := by
    decide +kernel
  intro a ha
  exact of_decide_eq_true ((List.all_eq_true.mp hb) a ha)

theorem base_cover : Covers 26325 1 := by
  intro x hxA hxB
  simp only [Nat.mul_one] at hxA hxB
  have hx12 : 12 ≤ x := by omega
  have hxU : x ≤ 26177 := by omega
  have hstep : stepOK RESTasc 170 = true := by
    decide +kernel
  have hrec := reach_interval_of_step RESTasc FIRST 170
      (fun y hy1 hy2 => first_cover hy1 (by omega))
      hstep
  have hxsum : x ≤ 170 + RESTasc.sum := by
    have hsum : RESTasc.sum = 26007 := by decide +kernel
    omega
  have hxmem : x ∈ reach (REST ++ FIRST) := by
    have h := hrec x hx12 hxsum
    simpa [RESTasc] using h
  obtain ⟨s, hs, hsum⟩ := mem_reach_sound base_list_nodup hxmem
  refine ⟨s, ?_, hsum⟩
  intro a ha
  exact base_list_subset a (hs a ha)

lemma interval_decomp {L U p X : Nat} (hp : 0 < p) (hwidth : p ≤ U - L)
    (hL : (p + 1) * L ≤ X) (hU : X ≤ (p + 1) * U) :
    ∃ y z, L ≤ y ∧ y ≤ U ∧ L ≤ z ∧ z ≤ U ∧ X = y + p * z := by
  have hLU : L ≤ U := by omega
  let z := min U ((X - L) / p)
  have hzU : z ≤ U := min_le_left _ _
  have hzdiv : z ≤ (X - L) / p := min_le_right _ _
  have hLX : L ≤ X := by
    have : L ≤ (p + 1) * L := Nat.le_mul_of_pos_left L (Nat.succ_pos p)
    omega
  have hzL : L ≤ z := by
    apply le_min
    · exact hLU
    · rw [Nat.le_div_iff_mul_le hp]
      have hL' : L * p + L ≤ X := by
        calc L * p + L = (p + 1) * L := by ring
          _ ≤ X := hL
      omega
  have hz_mul : p * z ≤ X - L := by
    have h1 : z * p ≤ X - L := (Nat.le_div_iff_mul_le hp).mp hzdiv
    rwa [Nat.mul_comm] at h1
  have hyL : L ≤ X - p * z := by omega
  have hyU : X - p * z ≤ U := by
    let q := (X - L) / p
    rcases le_total U q with hUq | hqU
    · have hz_eq : z = U := min_eq_left hUq
      have hU' : X ≤ p * U + U := by
        calc X ≤ (p + 1) * U := hU
          _ = p * U + U := by ring
      rw [hz_eq]
      omega
    · have hz_eq : z = q := min_eq_right hqU
      have hmod : p * q + (X - L) % p = X - L := by
        simpa [q] using Nat.div_add_mod (X - L) p
      have hm := Nat.mod_lt (X - L) hp
      have hLpU : L + p ≤ U := by omega
      have hsub : X - p * q = L + (X - L) % p := by omega
      have hle : L + (X - L) % p ≤ U := by omega
      rw [hz_eq, hsub]
      exact hle
  refine ⟨X - p * z, z, hyL, hyU, hzL, hzU, ?_⟩
  omega

/-- The ratio invariant `m ≤ 26337 * R` is preserved by every extension step. -/
lemma ratio_step {m R p : Nat} (hmR : m ≤ 26337 * R) :
    m * p ≤ 26337 * (R * (p + 1)) := by
  have h1 : m * p ≤ 26337 * R * p := Nat.mul_le_mul_right p hmR
  have h2 : 26337 * R * p ≤ 26337 * R * (p + 1) :=
    Nat.mul_le_mul_left (26337 * R) (Nat.le_succ p)
  refine Nat.le_trans h1 (Nat.le_trans h2 ?_)
  exact Nat.le_of_eq (by ring)

/-- Extension of a cover by a new prime factor.

The hypothesis `hmR : m ≤ 26337 * R` is necessary: without it the statement is
false (e.g. `m = 52511`, `R = 1`, `p = 613` makes `Covers m R` vacuous while
the conclusion fails at `x = 2`). It holds at `base_cover` and is preserved by
`ratio_step`. -/
theorem extend_cover {m R p : Nat} (h : Covers m R) (hm : 0 < m)
    (hcop : p.Coprime m) (hp : p.Prime) (hpR : p ≤ 26165 * R)
    (hmR : m ≤ 26337 * R) :
    Covers (m * p) (R * (p + 1)) := by
  intro x hxA hxB
  have hp2 : 2 ≤ p := hp.two_le
  have hp0 : 0 < p := hp.pos
  have hR0 : 0 < R := by
    by_contra hRn
    have hRz : R = 0 := Nat.eq_zero_of_not_pos hRn
    omega
  set L : Nat := 26337 * R - m with hLdef
  set U : Nat := 52502 * R - m with hUdef
  have hLadd : L + m = 26337 * R := by omega
  have hUadd : U + m = 52502 * R := by omega
  have hUL : U = L + 26165 * R := by omega
  have hwidth : p ≤ U - L := by omega
  have hxA' : (p + 1) * (26337 * R) ≤ m * p + x := by
    have hEq : 26337 * (R * (p + 1)) = (p + 1) * (26337 * R) := by ring
    rwa [hEq] at hxA
  have hxB' : m * p + x ≤ (p + 1) * (52502 * R) := by
    have hEq : 52502 * (R * (p + 1)) = (p + 1) * (52502 * R) := by ring
    rwa [hEq] at hxB
  have hxlow : (p + 1) * L + m ≤ x := by
    have h1 : (p + 1) * L + m + p * m ≤ m * p + x := by
      calc (p + 1) * L + m + p * m
          = (p + 1) * (L + m) := by ring
        _ = (p + 1) * (26337 * R) := by rw [hLadd]
        _ ≤ m * p + x := hxA'
    rw [Nat.mul_comm m p] at h1
    omega
  have hxup : x ≤ (p + 1) * U + m := by
    have h1 : m * p + x ≤ (p + 1) * U + m + p * m := by
      calc m * p + x
          ≤ (p + 1) * (52502 * R) := hxB'
        _ = (p + 1) * (U + m) := by rw [hUadd]
        _ = (p + 1) * U + m + p * m := by ring
    rw [Nat.mul_comm m p] at h1
    omega
  have hxm : m ≤ x := by
    have hnonneg : 0 ≤ (p + 1) * L := Nat.zero_le _
    omega
  set X : Nat := x - m with hXdef
  have hXlow : (p + 1) * L ≤ X := by omega
  have hXup : X ≤ (p + 1) * U := by omega
  obtain ⟨y, z, hyL, hyU, hzL, hzU, hXeq⟩ :=
    interval_decomp hp0 hwidth hXlow hXup
  have hyA : 26337 * R ≤ m + y := by omega
  have hyB : m + y ≤ 52502 * R := by omega
  have hzA : 26337 * R ≤ m + z := by omega
  have hzB : m + z ≤ 52502 * R := by omega
  obtain ⟨S, hSsub, hSsum⟩ := h y hyA hyB
  obtain ⟨T, hTsub, hTsum⟩ := h z hzA hzB
  have hpnotdvd : ¬ p ∣ m := (hp.coprime_iff_not_dvd).mp hcop
  have hm_lt_mp : m < m * p := by
    have h2 : m * 2 ≤ m * p := Nat.mul_le_mul_left m hp2
    have hm2 : m < m * 2 := by omega
    exact Nat.lt_of_lt_of_le hm2 h2
  have hS_proper : ∀ a ∈ S, a ∈ (m * p).properDivisors := by
    intro a haS
    rcases Nat.mem_properDivisors.mp (hSsub haS) with ⟨hadiv, hltm⟩
    exact Nat.mem_properDivisors.mpr
      ⟨dvd_mul_of_dvd_left hadiv p, Nat.lt_of_lt_of_le hltm (Nat.le_of_lt hm_lt_mp)⟩
  let scaled : Finset Nat := T.image (fun d => p * d)
  have hscaled_proper : ∀ a ∈ scaled, a ∈ (m * p).properDivisors := by
    intro a ha
    change a ∈ T.image (fun d => p * d) at ha
    rcases Finset.mem_image.mp ha with ⟨d, hdT, hpd⟩
    subst hpd
    rcases Nat.mem_properDivisors.mp (hTsub hdT) with ⟨hddiv, hdlt⟩
    have hdvd : p * d ∣ m * p := by
      have h := mul_dvd_mul_left p hddiv
      simpa [Nat.mul_comm] using h
    have hlt : p * d < m * p := by
      have h := Nat.mul_lt_mul_of_pos_left hdlt hp0
      simpa [Nat.mul_comm] using h
    exact Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩
  have hm_proper : m ∈ (m * p).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_right m p, hm_lt_mp⟩
  have hdisj1 : Disjoint S scaled := by
    rw [Finset.disjoint_left]
    intro a haS haScaled
    have ha_div_m : a ∣ m := (Nat.mem_properDivisors.mp (hSsub haS)).1
    change a ∈ T.image (fun d => p * d) at haScaled
    rcases Finset.mem_image.mp haScaled with ⟨d, hdT, hpd⟩
    have hp_dvd_a : p ∣ a := ⟨d, hpd.symm⟩
    exact hpnotdvd (dvd_trans hp_dvd_a ha_div_m)
  have hm_not_union : m ∉ S ∪ scaled := by
    intro hmU
    rw [Finset.mem_union] at hmU
    rcases hmU with hmS | hmScaled
    · have := (Nat.mem_properDivisors.mp (hSsub hmS)).2
      omega
    · change m ∈ T.image (fun d => p * d) at hmScaled
      rcases Finset.mem_image.mp hmScaled with ⟨d, hdT, hpd⟩
      have hp_dvd_m : p ∣ m := ⟨d, hpd.symm⟩
      exact hpnotdvd hp_dvd_m
  have hdisj2 : Disjoint (S ∪ scaled) {m} := by
    rw [Finset.disjoint_singleton_right]
    exact hm_not_union
  let s : Finset Nat := S ∪ scaled ∪ {m}
  have hsum_scaled : scaled.sum id = p * z := by
    have hinj : Set.InjOn (fun d : Nat => p * d) ↑T := by
      intro a ha b hb hab
      exact Nat.mul_left_cancel hp0 hab
    have h1 : scaled.sum id = ∑ d ∈ T, p * d := by
      change (Finset.image (fun d : Nat => p * d) T).sum id = ∑ d ∈ T, p * d
      rw [Finset.sum_image hinj]
      simp only [id_eq]
    rw [h1, ← Finset.mul_sum]
    simpa using congrArg (fun t => p * t) hTsum
  have hsum_U : (S ∪ scaled).sum id = y + p * z := by
    rw [Finset.sum_union hdisj1]
    rw [hSsum, hsum_scaled]
  have hsum_s : s.sum id = x := by
    change ((S ∪ scaled) ∪ {m}).sum id = x
    rw [Finset.sum_union hdisj2]
    have hsingle : ({m} : Finset Nat).sum id = m := by simp
    rw [hsingle, hsum_U]
    have hxX : x = X + m := by omega
    rw [hxX, hXeq]
  refine ⟨s, ?_, hsum_s⟩
  intro a ha
  change a ∈ (S ∪ scaled) ∪ {m} at ha
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton] at ha
  rcases ha with (haS | haScaled) | rfl
  · exact hS_proper a haS
  · exact hscaled_proper a haScaled
  · exact hm_proper


/-- Specialized lower/upper mean bounds for p = 613, Q = 2806. -/
theorem mean_bounds_613 (a b c d : Nat)
    (ha : 615 ≤ a) (hb : 615 ≤ b) (hc : 615 ≤ c) (hd : 615 ≤ d)
    (hcap : 26325 * 613 * a * b * c * d < 10 ^ 21) :
    (26337 * ((613 + 1) * (a + 1) * (b + 1) * (c + 1) * (d + 1)) ≤
      2 * (26325 * 613 * a * b * c * d)) ∧
    (2 * (26325 * 613 * a * b * c * d) ≤
      52502 * ((613 + 1) * (a + 1) * (b + 1) * (c + 1) * (d + 1))) := by
  constructor
  · exact mean_lower (p := 613) (Q := 2806) (Or.inl ⟨rfl, rfl⟩) ha hb hc hd hcap
  · exact mean_upper (p := 613) (Q := 2806) (Or.inl ⟨rfl, rfl⟩) ha hb hc hd hcap

/-- Specialized lower/upper mean bounds for p = 631, Q = 2786. -/
theorem mean_bounds_631 (a b c d : Nat)
    (ha : 633 ≤ a) (hb : 633 ≤ b) (hc : 633 ≤ c) (hd : 633 ≤ d)
    (hcap : 26325 * 631 * a * b * c * d < 10 ^ 21) :
    (26337 * ((631 + 1) * (a + 1) * (b + 1) * (c + 1) * (d + 1)) ≤
      2 * (26325 * 631 * a * b * c * d)) ∧
    (2 * (26325 * 631 * a * b * c * d) ≤
      52502 * ((631 + 1) * (a + 1) * (b + 1) * (c + 1) * (d + 1))) := by
  constructor
  · exact mean_lower (p := 631) (Q := 2786) (Or.inr (Or.inl ⟨rfl, rfl⟩)) ha hb hc hd hcap
  · exact mean_upper (p := 631) (Q := 2786) (Or.inr (Or.inl ⟨rfl, rfl⟩)) ha hb hc hd hcap

/-- Specialized lower/upper mean bounds for p = 643, Q = 2773. -/
theorem mean_bounds_643 (a b c d : Nat)
    (ha : 645 ≤ a) (hb : 645 ≤ b) (hc : 645 ≤ c) (hd : 645 ≤ d)
    (hcap : 26325 * 643 * a * b * c * d < 10 ^ 21) :
    (26337 * ((643 + 1) * (a + 1) * (b + 1) * (c + 1) * (d + 1)) ≤
      2 * (26325 * 643 * a * b * c * d)) ∧
    (2 * (26325 * 643 * a * b * c * d) ≤
      52502 * ((643 + 1) * (a + 1) * (b + 1) * (c + 1) * (d + 1))) := by
  constructor
  · exact mean_lower (p := 643) (Q := 2773) (Or.inr (Or.inr ⟨rfl, rfl⟩)) ha hb hc hd hcap
  · exact mean_upper (p := 643) (Q := 2773) (Or.inr (Or.inr ⟨rfl, rfl⟩)) ha hb hc hd hcap


private lemma prime_coprime_26325 {q : ℕ} (hq : q.Prime) (h13 : 13 < q) :
    q.Coprime 26325 := by
  rw [show (26325 : ℕ) = 3 ^ 4 * 5 ^ 2 * 13 by norm_num]
  rw [hq.coprime_iff_not_dvd]
  intro hd
  have hd' : q ∣ 3 ^ 4 * (5 ^ 2 * 13) := by
    simpa [Nat.mul_assoc] using hd
  rcases hq.dvd_mul.mp hd' with h | h
  · exact absurd (Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow h)) (by omega)
  · rcases hq.dvd_mul.mp h with h | h
    · exact absurd (Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow h)) (by omega)
    · exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)

private lemma coprime_of_prime_lt {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (h : r < q) :
    q.Coprime r := by
  rw [hq.coprime_iff_not_dvd]
  intro hd
  have hrpos : 0 < r := by have := hr.two_le; omega
  exact absurd (Nat.le_of_dvd hrpos hd) (by omega)

private lemma lower_p_first {p a b c d e ea eb ec ed : ℕ}
    (hp : 0 < p) (ha : p + 2 ≤ a) (hb : p + 2 ≤ b) (hc : p + 2 ≤ c) (hd : p + 2 ≤ d)
    (hea : 1 ≤ ea) (heb : 1 ≤ eb) (hec : 1 ≤ ec) (hed : 1 ≤ ed)
    (he2 : 2 ≤ e) :
    (26325 : ℕ) * p ^ 2 * (p + 2) ^ 4 ≤
      26325 * p ^ e * a ^ ea * b ^ eb * c ^ ec * d ^ ed := by
  have hpe : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp he2
  have ha1 : p + 2 ≤ a ^ ea := by
    calc p + 2 ≤ a := ha
      _ ≤ a ^ ea := Nat.le_self_pow (by omega : ea ≠ 0) a
  have hb1 : p + 2 ≤ b ^ eb := by
    calc p + 2 ≤ b := hb
      _ ≤ b ^ eb := Nat.le_self_pow (by omega : eb ≠ 0) b
  have hc1 : p + 2 ≤ c ^ ec := by
    calc p + 2 ≤ c := hc
      _ ≤ c ^ ec := Nat.le_self_pow (by omega : ec ≠ 0) c
  have hd1 : p + 2 ≤ d ^ ed := by
    calc p + 2 ≤ d := hd
      _ ≤ d ^ ed := Nat.le_self_pow (by omega : ed ≠ 0) d
  have htailprod : (p + 2) ^ 4 ≤ a ^ ea * b ^ eb * c ^ ec * d ^ ed := by
    calc (p + 2) ^ 4 = (p + 2) * (p + 2) * (p + 2) * (p + 2) := by ring
      _ ≤ a ^ ea * b ^ eb * c ^ ec * d ^ ed := by gcongr
  have hprod : (26325 : ℕ) * (p ^ 2 * (p + 2) ^ 4) ≤
      26325 * (p ^ e * (a ^ ea * b ^ eb * c ^ ec * d ^ ed)) :=
    Nat.mul_le_mul_left 26325 (Nat.mul_le_mul hpe htailprod)
  calc (26325 : ℕ) * p ^ 2 * (p + 2) ^ 4 = 26325 * (p ^ 2 * (p + 2) ^ 4) := by ring
    _ ≤ 26325 * (p ^ e * (a ^ ea * b ^ eb * c ^ ec * d ^ ed)) := hprod
    _ = 26325 * p ^ e * a ^ ea * b ^ eb * c ^ ec * d ^ ed := by ring

private lemma lower_tail_first {p e x y z w ex ey ez ew : ℕ}
    (hpe : p ≤ p ^ e)
    (hx : p + 2 ≤ x) (hy : p + 2 ≤ y) (hz : p + 2 ≤ z) (hw : p + 2 ≤ w)
    (hex : 2 ≤ ex) (hey : 1 ≤ ey) (hez : 1 ≤ ez) (hew : 1 ≤ ew) :
    (26325 : ℕ) * p * (p + 2) ^ 5 ≤
      26325 * p ^ e * x ^ ex * y ^ ey * z ^ ez * w ^ ew := by
  have hx0 : 0 < x := by omega
  have hex1 : (p + 2) ^ 2 ≤ x ^ ex := by
    calc (p + 2) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
      _ ≤ x ^ ex := Nat.pow_le_pow_right hx0 hex
  have hy1 : p + 2 ≤ y ^ ey := by
    calc p + 2 ≤ y := hy
      _ ≤ y ^ ey := Nat.le_self_pow (by omega : ey ≠ 0) y
  have hz1 : p + 2 ≤ z ^ ez := by
    calc p + 2 ≤ z := hz
      _ ≤ z ^ ez := Nat.le_self_pow (by omega : ez ≠ 0) z
  have hw1 : p + 2 ≤ w ^ ew := by
    calc p + 2 ≤ w := hw
      _ ≤ w ^ ew := Nat.le_self_pow (by omega : ew ≠ 0) w
  have htail : (p + 2) ^ 5 ≤ x ^ ex * y ^ ey * z ^ ez * w ^ ew := by
    calc (p + 2) ^ 5 = (p + 2) ^ 2 * (p + 2) * (p + 2) * (p + 2) := by ring
      _ ≤ x ^ ex * y ^ ey * z ^ ez * w ^ ew := by gcongr
  have hprod : (26325 : ℕ) * (p * (p + 2) ^ 5) ≤
      26325 * (p ^ e * (x ^ ex * y ^ ey * z ^ ez * w ^ ew)) :=
    Nat.mul_le_mul_left 26325 (Nat.mul_le_mul hpe htail)
  calc (26325 : ℕ) * p * (p + 2) ^ 5 = 26325 * (p * (p + 2) ^ 5) := by ring
    _ ≤ 26325 * (p ^ e * (x ^ ex * y ^ ey * z ^ ez * w ^ ew)) := hprod
    _ = 26325 * p ^ e * x ^ ex * y ^ ey * z ^ ez * w ^ ew := by ring

private lemma exponents_one {p a b c d e ea eb ec ed : ℕ}
    (hp : 2 ≤ p) (ha : p + 2 ≤ a) (hb : p + 2 ≤ b) (hc : p + 2 ≤ c) (hd : p + 2 ≤ d)
    (he : 1 ≤ e) (hea : 1 ≤ ea) (heb : 1 ≤ eb) (hec : 1 ≤ ec) (hed : 1 ≤ ed)
    (hn : 26325 * p ^ e * a ^ ea * b ^ eb * c ^ ec * d ^ ed < 10 ^ 21)
    (hbigp : 10 ^ 21 ≤ 26325 * p ^ 2 * (p + 2) ^ 4)
    (hbigtail : 10 ^ 21 ≤ 26325 * p * (p + 2) ^ 5) :
    e = 1 ∧ ea = 1 ∧ eb = 1 ∧ ec = 1 ∧ ed = 1 := by
  have hp0 : 0 < p := by omega
  have hple : p ≤ p ^ e := Nat.le_self_pow (by omega : e ≠ 0) p
  have he_eq : e = 1 := by
    by_contra hne
    have he2 : 2 ≤ e := by omega
    have hlow : 10 ^ 21 ≤ 26325 * p ^ e * a ^ ea * b ^ eb * c ^ ec * d ^ ed :=
      le_trans hbigp (lower_p_first hp0 ha hb hc hd hea heb hec hed he2)
    omega
  have htail_bound : ∀ {x y z w ex ey ez ew : ℕ},
      p + 2 ≤ x → p + 2 ≤ y → p + 2 ≤ z → p + 2 ≤ w →
      2 ≤ ex → 1 ≤ ey → 1 ≤ ez → 1 ≤ ew →
      10 ^ 21 ≤ 26325 * p ^ e * x ^ ex * y ^ ey * z ^ ez * w ^ ew := by
    intro x y z w ex ey ez ew hx hy hz hw hex hey hez hew
    exact le_trans hbigtail (lower_tail_first hple hx hy hz hw hex hey hez hew)
  have ha_eq : ea = 1 := by
    by_contra hne
    have h2 : 2 ≤ ea := by omega
    have hlow := htail_bound (x := a) (y := b) (z := c) (w := d)
      (ex := ea) (ey := eb) (ez := ec) (ew := ed) ha hb hc hd h2 heb hec hed
    omega
  have hb_eq : eb = 1 := by
    by_contra hne
    have h2 : 2 ≤ eb := by omega
    have hlow := htail_bound (x := b) (y := a) (z := c) (w := d)
      (ex := eb) (ey := ea) (ez := ec) (ew := ed) hb ha hc hd h2 hea hec hed
    rw [show 26325 * p ^ e * b ^ eb * a ^ ea * c ^ ec * d ^ ed =
      26325 * p ^ e * a ^ ea * b ^ eb * c ^ ec * d ^ ed by ring] at hlow
    omega
  have hc_eq : ec = 1 := by
    by_contra hne
    have h2 : 2 ≤ ec := by omega
    have hlow := htail_bound (x := c) (y := a) (z := b) (w := d)
      (ex := ec) (ey := ea) (ez := eb) (ew := ed) hc ha hb hd h2 hea heb hed
    rw [show 26325 * p ^ e * c ^ ec * a ^ ea * b ^ eb * d ^ ed =
      26325 * p ^ e * a ^ ea * b ^ eb * c ^ ec * d ^ ed by ring] at hlow
    omega
  have hd_eq : ed = 1 := by
    by_contra hne
    have h2 : 2 ≤ ed := by omega
    have hlow := htail_bound (x := d) (y := a) (z := b) (w := c)
      (ex := ed) (ey := ea) (ez := eb) (ew := ec) hd ha hb hc h2 hea heb hec
    rw [show 26325 * p ^ e * d ^ ed * a ^ ea * b ^ eb * c ^ ec =
      26325 * p ^ e * a ^ ea * b ^ eb * c ^ ec * d ^ ed by ring] at hlow
    omega
  exact ⟨he_eq, ha_eq, hb_eq, hc_eq, hd_eq⟩

private lemma tail_le_bound_first {p x y z w : ℕ}
    (hy : p + 2 ≤ y) (hz : p + 2 ≤ z) (hw : p + 2 ≤ w)
    (h : (26325 : ℕ) * p * x * y * z * w < 10 ^ 21)
    (hbig : 10 ^ 21 ≤ (26325 : ℕ) * p * (26165 * (p + 1) + 1) * (p + 2) ^ 3) :
    x ≤ 26165 * (p + 1) := by
  by_contra hxle
  have hx : 26165 * (p + 1) + 1 ≤ x := by omega
  have hyzw : (p + 2) ^ 3 ≤ y * z * w := by
    calc (p + 2) ^ 3 = (p + 2) * (p + 2) * (p + 2) := by ring
      _ ≤ y * z * w := by gcongr
  have h1 : (26325 : ℕ) * p * (26165 * (p + 1) + 1) ≤ 26325 * p * x := by gcongr
  have h2 : ((26325 : ℕ) * p * (26165 * (p + 1) + 1)) * (p + 2) ^ 3 ≤
      (26325 * p * x) * (y * z * w) := Nat.mul_le_mul h1 hyzw
  have hlow : (26325 : ℕ) * p * (26165 * (p + 1) + 1) * (p + 2) ^ 3 ≤
      26325 * p * x * y * z * w := by
    calc (26325 : ℕ) * p * (26165 * (p + 1) + 1) * (p + 2) ^ 3
        = ((26325 * p * (26165 * (p + 1) + 1)) * (p + 2) ^ 3) := by ring
      _ ≤ (26325 * p * x) * (y * z * w) := h2
      _ = 26325 * p * x * y * z * w := by ring
  omega

private def BoxCloses (p next : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3, 4, true), (5, 2, true), (13, 1, true), (p, 1, false)] xs ∧
    ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next ∧ ys.length = 4 →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    (((xs ++ ys).map (fun x : ℕ × ℕ => x.1 ^ x.2)).prod) < 10 ^ 21 →
    (((xs ++ ys).map (fun x : ℕ × ℕ => x.1 ^ x.2)).prod).Weird →
    (∀ d ∈ (((xs ++ ys).map (fun x : ℕ × ℕ => x.1 ^ x.2)).prod).properDivisors, d.Deficient) → False

private lemma hmR_step {m R p : ℕ} (hmR : m ≤ 26337 * R) :
    m * p ≤ 26337 * (R * (p + 1)) := by
  calc m * p ≤ (26337 * R) * p := Nat.mul_le_mul_right p hmR
    _ ≤ (26337 * R) * (p + 1) := Nat.mul_le_mul_left _ (Nat.le_succ p)
    _ = 26337 * (R * (p + 1)) := by ring

private lemma covers_five {p a b c d : ℕ}
    (hp : p.Prime) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (h13p : 13 < p) (hcop0 : p.Coprime 26325) (hp26165 : p ≤ 26165)
    (hpa : p < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (haB : a ≤ 26165 * (p + 1))
    (hbB : b ≤ 26165 * (p + 1))
    (hcB : c ≤ 26165 * (p + 1))
    (hdB : d ≤ 26165 * (p + 1)) :
    Covers (26325 * p * a * b * c * d)
      ((p + 1) * (a + 1) * (b + 1) * (c + 1) * (d + 1)) := by
  have hp0 : 0 < p := by have := hp.two_le; omega
  have ha0 : 0 < a := by have := ha.two_le; omega
  have h0 : Covers 26325 1 := base_cover
  have hmR0 : 26325 ≤ 26337 * 1 := by norm_num
  have h1 : Covers (26325 * p) (p + 1) := by
    have hstep := extend_cover h0 (by norm_num : 0 < 26325) hcop0 hp hp26165 hmR0
    simpa using hstep
  have hmR1 : 26325 * p ≤ 26337 * (p + 1) := by
    simpa using hmR_step (m := 26325) (R := 1) (p := p) hmR0
  have hca : a.Coprime 26325 := prime_coprime_26325 ha (by omega)
  have hcap : a.Coprime p := coprime_of_prime_lt ha hp hpa
  have hcop1 : a.Coprime (26325 * p) := Nat.Coprime.mul_right hca hcap
  have hm1 : 0 < 26325 * p := Nat.mul_pos (by norm_num) hp0
  have h2 : Covers (26325 * p * a) ((p + 1) * (a + 1)) := by
    have hstep := extend_cover h1 hm1 hcop1 ha haB hmR1
    simpa [Nat.mul_assoc] using hstep
  have hmR2 : (26325 * p) * a ≤ 26337 * ((p + 1) * (a + 1)) := hmR_step hmR1
  have hcb26325 : b.Coprime 26325 := prime_coprime_26325 hb (by omega)
  have hcbp : b.Coprime p := coprime_of_prime_lt hb hp (by omega)
  have hcba : b.Coprime a := coprime_of_prime_lt hb ha hab
  have hcop2 : b.Coprime ((26325 * p) * a) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right hcb26325 hcbp) hcba
  have hm2 : 0 < (26325 * p) * a := Nat.mul_pos hm1 ha0
  have hside_b : b ≤ 26165 * ((p + 1) * (a + 1)) := by
    have hle : p + 1 ≤ (p + 1) * (a + 1) := Nat.le_mul_of_pos_right (p + 1) (by omega)
    exact le_trans hbB (Nat.mul_le_mul_left 26165 hle)
  have h3 : Covers (((26325 * p) * a) * b) (((p + 1) * (a + 1)) * (b + 1)) := by
    have hstep := extend_cover h2 hm2 hcop2 hb hside_b hmR2
    simpa [Nat.mul_assoc] using hstep
  have hmR3 : ((26325 * p) * a) * b ≤ 26337 * (((p + 1) * (a + 1)) * (b + 1)) :=
    hmR_step hmR2
  have hcc26325 : c.Coprime 26325 := prime_coprime_26325 hc (by omega)
  have hccp : c.Coprime p := coprime_of_prime_lt hc hp (by omega)
  have hcca : c.Coprime a := coprime_of_prime_lt hc ha (by omega)
  have hccb : c.Coprime b := coprime_of_prime_lt hc hb hbc
  have hcop3 : c.Coprime (((26325 * p) * a) * b) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (Nat.Coprime.mul_right hcc26325 hccp) hcca) hccb
  have hc0 : 0 < c := by have := hc.two_le; omega
  have hm3 : 0 < (((26325 * p) * a) * b) := Nat.mul_pos hm2 hb.pos
  have hside_c : c ≤ 26165 * (((p + 1) * (a + 1)) * (b + 1)) := by
    have hle1 : p + 1 ≤ (p + 1) * (a + 1) :=
      Nat.le_mul_of_pos_right (p + 1) (by omega)
    have hle2 : (p + 1) * (a + 1) ≤ ((p + 1) * (a + 1)) * (b + 1) :=
      Nat.le_mul_of_pos_right ((p + 1) * (a + 1)) (by omega)
    exact le_trans hcB (Nat.mul_le_mul_left 26165 (le_trans hle1 hle2))
  have h4 : Covers ((((26325 * p) * a) * b) * c)
      ((((p + 1) * (a + 1)) * (b + 1)) * (c + 1)) := by
    have hstep := extend_cover h3 hm3 hcop3 hc hside_c hmR3
    simpa [Nat.mul_assoc] using hstep
  have hmR4 : (((26325 * p) * a) * b) * c ≤
      26337 * ((((p + 1) * (a + 1)) * (b + 1)) * (c + 1)) :=
    hmR_step hmR3
  have hcd26325 : d.Coprime 26325 := prime_coprime_26325 hd (by omega)
  have hcdp : d.Coprime p := coprime_of_prime_lt hd hp (by omega)
  have hcda : d.Coprime a := coprime_of_prime_lt hd ha (by omega)
  have hcdb : d.Coprime b := coprime_of_prime_lt hd hb (by omega)
  have hcdc : d.Coprime c := coprime_of_prime_lt hd hc hcd
  have hcop4 : d.Coprime ((((26325 * p) * a) * b) * c) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right (Nat.Coprime.mul_right hcd26325 hcdp) hcda) hcdb) hcdc
  have hm4 : 0 < ((((26325 * p) * a) * b) * c) := Nat.mul_pos hm3 hc0
  have hside_d : d ≤ 26165 * ((((p + 1) * (a + 1)) * (b + 1)) * (c + 1)) := by
    have hle1 : p + 1 ≤ (p + 1) * (a + 1) :=
      Nat.le_mul_of_pos_right (p + 1) (by omega)
    have hle2 : (p + 1) * (a + 1) ≤ ((p + 1) * (a + 1)) * (b + 1) :=
      Nat.le_mul_of_pos_right ((p + 1) * (a + 1)) (by omega)
    have hle3 : ((p + 1) * (a + 1)) * (b + 1) ≤
        (((p + 1) * (a + 1)) * (b + 1)) * (c + 1) :=
      Nat.le_mul_of_pos_right (((p + 1) * (a + 1)) * (b + 1)) (by omega)
    exact le_trans hdB (Nat.mul_le_mul_left 26165 (le_trans hle1 (le_trans hle2 hle3)))
  have h5 : Covers (((((26325 * p) * a) * b) * c) * d)
      (((((p + 1) * (a + 1)) * (b + 1)) * (c + 1)) * (d + 1)) := by
    have hstep := extend_cover h4 hm4 hcop4 hd hside_d hmR4
    simpa [Nat.mul_assoc] using hstep
  simpa [Nat.mul_assoc] using h5

private theorem closes_of
    (p next : ℕ) (hp : p.Prime) (h13p : 13 < p) (hp26165 : p ≤ 26165)
    (hnext : next = p + 2)
    (hcop0 : p.Coprime 26325)
    (hbigp : 10 ^ 21 ≤ 26325 * p ^ 2 * (p + 2) ^ 4)
    (hbigtail : 10 ^ 21 ≤ 26325 * p * (p + 2) ^ 5)
    (hbigside : 10 ^ 21 ≤ 26325 * p * (26165 * (p + 1) + 1) * (p + 2) ^ 3)
    (hmean : ∀ a b c d : ℕ, p + 2 ≤ a → p + 2 ≤ b → p + 2 ≤ c → p + 2 ≤ d →
      26325 * p * a * b * c * d < 10 ^ 21 →
      26337 * ((p + 1) * (a + 1) * (b + 1) * (c + 1) * (d + 1))
          ≤ 2 * (26325 * p * a * b * c * d) ∧
        2 * (26325 * p * a * b * c * d)
          ≤ 52502 * ((p + 1) * (a + 1) * (b + 1) * (c + 1) * (d + 1))) :
    BoxCloses p next := by
  intro xs ys hstruct hpair
  rcases hstruct with ⟨hs, hy, hlen⟩
  rcases hpair with ⟨hprime, hpw⟩
  set n : ℕ := ((xs ++ ys).map (fun (p, e) => p ^ e)).prod with hn_def
  intro hnlt hw hdef
  have hxslen : xs.length = 4 := by
    have := hs.length_eq
    simpa using this.symm
  obtain ⟨x0, x1, x2, x3, rfl⟩ := List.length_eq_four.mp hxslen
  obtain ⟨y0, y1, y2, y3, rfl⟩ := List.length_eq_four.mp hlen
  simp only [List.forall₂_cons] at hs
  simp at hs
  simp only [List.foldr_cons, List.foldr_nil] at hy
  rcases hs with ⟨hx0, hx1, hx2, hx3⟩
  rcases hx0 with ⟨_, h0p, _, h0e⟩
  rcases hx1 with ⟨_, h1p, _, h1e⟩
  rcases hx2 with ⟨_, h2p, _, h2e⟩
  rcases hx3 with ⟨hx3p, h3p, h3e⟩
  rcases x0 with ⟨x0p, x0e⟩
  rcases x1 with ⟨x1p, x1e⟩
  rcases x2 with ⟨x2p, x2e⟩
  rcases x3 with ⟨x3p, ep⟩
  simp at h0p h0e h1p h1e h2p h2e h3p h3e
  subst x0p; subst x0e; subst x1p; subst x1e; subst x2p; subst x2e; subst x3p
  rcases y0 with ⟨a, ea⟩
  rcases y1 with ⟨b, eb⟩
  rcases y2 with ⟨c, ec⟩
  rcases y3 with ⟨d, edx⟩
  simp only [and_true] at hy
  rcases hy with ⟨hnext_a, _, ha_prime, _, hea, hab_ge, _, hb_prime, _, heb,
    hbc_ge, _, hc_prime, _, hec, hcd_ge, _, hd_prime, _, hed⟩
  have ha_lb : p + 2 ≤ a := by omega
  have hb_lb : p + 2 ≤ b := by omega
  have hc_lb : p + 2 ≤ c := by omega
  have hd_lb : p + 2 ≤ d := by omega
  have hp2 : 2 ≤ p := hp.two_le
  have hn_form : n = 26325 * p ^ ep * a ^ ea * b ^ eb * c ^ ec * d ^ edx := by
    rw [hn_def]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, pow_one, Nat.mul_one]
    norm_num
    ring
  have hnpow : 26325 * p ^ ep * a ^ ea * b ^ eb * c ^ ec * d ^ edx < 10 ^ 21 := by
    rw [hn_form] at hnlt
    exact hnlt
  obtain ⟨hep, hea1, heb1, hec1, hed1⟩ :=
    exponents_one hp2 ha_lb hb_lb hc_lb hd_lb h3e hea heb hec hed hnpow hbigp hbigtail
  have hn_linear : n = 26325 * p * a * b * c * d := by
    rw [hn_form, hep, hea1, heb1, hec1, hed1]
    simp
  have hcap : 26325 * p * a * b * c * d < 10 ^ 21 := by
    rw [← hn_linear]
    exact hnlt
  have ha_le : a ≤ 26165 * (p + 1) :=
    tail_le_bound_first hb_lb hc_lb hd_lb hcap hbigside
  have hb_le : b ≤ 26165 * (p + 1) := by
    have htmp : 26325 * p * b * a * c * d < 10 ^ 21 := by
      rw [show 26325 * p * b * a * c * d = 26325 * p * a * b * c * d by ring]
      exact hcap
    exact tail_le_bound_first ha_lb hc_lb hd_lb htmp hbigside
  have hc_le : c ≤ 26165 * (p + 1) := by
    have htmp : 26325 * p * c * a * b * d < 10 ^ 21 := by
      rw [show 26325 * p * c * a * b * d = 26325 * p * a * b * c * d by ring]
      exact hcap
    exact tail_le_bound_first ha_lb hb_lb hd_lb htmp hbigside
  have hd_le : d ≤ 26165 * (p + 1) := by
    have htmp : 26325 * p * d * a * b * c < 10 ^ 21 := by
      rw [show 26325 * p * d * a * b * c = 26325 * p * a * b * c * d by ring]
      exact hcap
    exact tail_le_bound_first ha_lb hb_lb hc_lb htmp hbigside
  have hcov : Covers (26325 * p * a * b * c * d)
      ((p + 1) * (a + 1) * (b + 1) * (c + 1) * (d + 1)) :=
    covers_five hp ha_prime hb_prime hc_prime hd_prime h13p hcop0 hp26165
      (by omega) (by omega) (by omega) (by omega) ha_le hb_le hc_le hd_le
  have hcovN : Covers n ((p + 1) * (a + 1) * (b + 1) * (c + 1) * (d + 1)) := by
    rw [hn_linear]
    exact hcov
  have hb := hmean a b c d ha_lb hb_lb hc_lb hd_lb hcap
  have hlow : 26337 * ((p + 1) * (a + 1) * (b + 1) * (c + 1) * (d + 1)) ≤ n + n := by
    rw [hn_linear]
    simpa [two_mul] using hb.1
  have hup : n + n ≤ 52502 * ((p + 1) * (a + 1) * (b + 1) * (c + 1) * (d + 1)) := by
    rw [hn_linear]
    simpa [two_mul] using hb.2
  obtain ⟨s, hs, hsum⟩ := hcovN n hlow hup
  have hnpos : 0 < n := by
    rw [hn_linear]
    have ha0 : 0 < a := by have := ha_prime.two_le; omega
    have hb0 : 0 < b := by have := hb_prime.two_le; omega
    have hc0 : 0 < c := by have := hc_prime.two_le; omega
    have hd0 : 0 < d := by have := hd_prime.two_le; omega
    have hp0 : 0 < p := by have := hp.two_le; omega
    positivity
  have hpseudo : n.Pseudoperfect := ⟨hnpos, s, hs, hsum⟩
  exact hw.2 hpseudo

theorem H2_proof : H2 := by
  dsimp only [H2]
  refine ⟨?_, ?_, ?_⟩
  · exact closes_of 613 615 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun a b c d ha hb hc hd hcap => mean_bounds_613 a b c d ha hb hc hd hcap)
  · exact closes_of 631 633 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun a b c d ha hb hc hd hcap => mean_bounds_631 a b c d ha hb hc hd hcap)
  · exact closes_of 643 645 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun a b c d ha hb hc hd hcap => mean_bounds_643 a b c d ha hb hc hd hcap)

theorem leaf_assembly : H2 := H2_proof

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1


-- Final wrapper required by `oma check`.
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2_proof
