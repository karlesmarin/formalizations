/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.StrongLoc

/-!
# Ducci I: pairwise arithmetic for the strong-closure proposition

Auxiliary module of the formalization accompanying the paper: it records what the listed lemmas
prove, and is not offered as a faithful formalization of any numbered statement of the paper. The
pairwise compatibility of the local first returns modulo the gcd of the periods, in the cases
`4 ∣ n` and `n ≡ 2 (mod 4)`.

## Main results

* `DucciI.pair_four`: pairwise compatibility when `4 ∣ n`
* `DucciI.pair_two`: pairwise compatibility when `n ≡ 2 (mod 4)`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

namespace DucciI

section Arith

theorem int_two_pow_dvd_of_nat {a b : ℕ} (h : a ∣ b) : (a : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr h

/-- Odd part removal: if `d = 2^w e` with `e` odd coprime to `n`, `e ∣ X` and `n 2^w ∣ X`, then
`n d ∣ X`. -/
theorem dvd_of_odd_part {n w e : ℕ} {X : ℤ} (he : Odd e) (hcop : Nat.Coprime e n)
    (heX : (e : ℤ) ∣ X) (h2 : ((n * 2 ^ w : ℕ) : ℤ) ∣ X) : ((n * (2 ^ w * e) : ℕ) : ℤ) ∣ X := by
  have hc : Nat.Coprime (n * 2 ^ w) e :=
    Nat.coprime_mul_iff_left.mpr
      ⟨hcop.symm, Nat.Coprime.pow_left w (Nat.coprime_two_left.mpr he)⟩
  have hic : IsCoprime ((n * 2 ^ w : ℕ) : ℤ) (e : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
  have := hic.mul_dvd h2 heX
  have e' : ((n * (2 ^ w * e) : ℕ) : ℤ) = ((n * 2 ^ w : ℕ) : ℤ) * e := by push_cast; ring
  rw [e']; exact this

theorem gcd_pos_ne {a b : ℕ} (ha : 0 < a) : Nat.gcd a b ≠ 0 := (Nat.gcd_pos_of_pos_left b ha).ne'

/-- Case `4 ∣ n`. -/
theorem pair_four {n gi gj ti tj pi pj b : ℕ} (h4 : 4 ∣ n)
    (hgi : 2 ∣ gi) (hgj : 2 ∣ gj) (hgi4 : ∀ w, 2 ^ w ∣ gi → w ≤ 1)
    (hodd : ∀ e, e ∣ gi → Odd e → Nat.Coprime e n)
    (hti : gi ∣ ti) (htj : gj ∣ tj)
    (hci : (ti : ℤ) ≡ 1 - pi [ZMOD 2 * n]) (hcj : (tj : ℤ) ≡ 1 - pj [ZMOD 2 * n])
    (hpi : n ∣ pi + 1) (hpj : n ∣ pj + 1) :
    ti * b ≡ tj * b [MOD Nat.gcd (n * gi) (n * gj)] ↔ pi ≡ pj [MOD 2 * n] ∨ 2 ∣ b := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl; have := Nat.eq_zero_of_zero_dvd hpi; omega)
  have hgi0 : 0 < gi := Nat.pos_of_ne_zero (by rintro rfl; have := hgi4 2 (dvd_zero _); omega)
  rw [Nat.gcd_mul_left, Nat.modEq_iff_dvd]
  set d := Nat.gcd gi gj with hd
  obtain ⟨e, he, hde⟩ : ∃ o, Odd o ∧ d = 2 ^ padicValNat 2 d * o :=
    exists_two_pow_mul_odd (gcd_pos_ne hgi0 (b := gj))
  set w := padicValNat 2 d
  have hdgi : d ∣ gi := Nat.gcd_dvd_left gi gj
  have hdgj : d ∣ gj := Nat.gcd_dvd_right gi gj
  have hw1 : w ≤ 1 := hgi4 w ((Dvd.intro e hde.symm).trans hdgi)
  have hw1' : 1 ≤ w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    have h2d : 2 ∣ d := Nat.dvd_gcd hgi hgj
    rw [hde, hw0, pow_zero, one_mul] at h2d
    exact (Nat.not_even_iff_odd.mpr he) (even_iff_two_dvd.mpr h2d)
  have hw : w = 1 := by omega
  have hecop : Nat.Coprime e n := hodd e ((Dvd.intro_left _ hde.symm).trans hdgi) he
  have heti : (e : ℤ) ∣ (ti : ℤ) :=
    Int.natCast_dvd_natCast.mpr (((Dvd.intro_left _ hde.symm).trans hdgi).trans hti)
  have hetj : (e : ℤ) ∣ (tj : ℤ) :=
    Int.natCast_dvd_natCast.mpr (((Dvd.intro_left _ hde.symm).trans hdgj).trans htj)
  set X : ℤ := ((tj * b : ℕ) : ℤ) - ((ti * b : ℕ) : ℤ) with hX
  have hXe : X = (b : ℤ) * (tj - ti) := by rw [hX]; push_cast; ring
  -- `n d ∣ X ↔ 2n ∣ X`
  have key : ((n * d : ℕ) : ℤ) ∣ X ↔ (2 * n : ℤ) ∣ X := by
    constructor
    · intro h
      refine dvd_trans ?_ h
      rw [hde, hw]
      exact ⟨e, by push_cast; ring⟩
    · intro h
      rw [hde, hw]
      apply dvd_of_odd_part he hecop
      · rw [hXe]; exact dvd_mul_of_dvd_right (dvd_sub hetj heti) _
      · have e : ((n * 2 ^ 1 : ℕ) : ℤ) = 2 * n := by push_cast; ring
        rw [e]; exact h
  rw [key]
  -- reduce to `p_i, p_j`
  obtain ⟨ai, hai⟩ := hpi
  obtain ⟨aj, haj⟩ := hpj
  have hmod : (2 * n : ℤ) ∣ X - (b : ℤ) * (n * ((ai : ℤ) - aj)) := by
    have h1 := (hcj.sub hci).symm.dvd
    have e1 : (1 - (pj : ℤ) - (1 - pi)) = n * ((ai : ℤ) - aj) := by
      have hai' : (pi : ℤ) + 1 = n * ai := by exact_mod_cast hai
      have haj' : (pj : ℤ) + 1 = n * aj := by exact_mod_cast haj
      linear_combination hai' - haj'
    rw [e1] at h1
    have := dvd_mul_of_dvd_right h1 (b : ℤ)
    rw [hXe]
    have e2 : (b : ℤ) * (tj - ti) - (b : ℤ) * (n * ((ai : ℤ) - aj)) =
        (b : ℤ) * ((tj - ti : ℤ) - (n * ((ai : ℤ) - aj))) := by ring
    rw [e2]
    exact this
  have hiff : (2 * n : ℤ) ∣ X ↔ (2 * n : ℤ) ∣ (b : ℤ) * (n * ((ai : ℤ) - aj)) := by
    constructor
    · intro h; have := dvd_sub h hmod; simpa using this
    · intro h; have := dvd_add hmod h; simpa using this
  rw [hiff]
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hcancel : (2 * n : ℤ) ∣ (b : ℤ) * (n * ((ai : ℤ) - aj)) ↔ (2 : ℤ) ∣ (b : ℤ) * ((ai : ℤ) - aj) := by
    rw [show (b : ℤ) * (n * ((ai : ℤ) - aj)) = ((b : ℤ) * ((ai : ℤ) - aj)) * n by ring]
    exact mul_dvd_mul_iff_right hn'
  rw [hcancel, Int.prime_two.dvd_mul]
  have hpp : pi ≡ pj [MOD 2 * n] ↔ (2 : ℤ) ∣ (ai : ℤ) - aj := by
    rw [Nat.modEq_iff_dvd]
    have hai2 : (pi : ℤ) + 1 = n * ai := by exact_mod_cast hai
    have haj2 : (pj : ℤ) + 1 = n * aj := by exact_mod_cast haj
    have e5 : (pj : ℤ) - pi = -(((ai : ℤ) - aj) * n) := by linear_combination haj2 - hai2
    push_cast
    rw [e5, dvd_neg]
    exact mul_dvd_mul_iff_right hn'
  have h2b : (2 : ℤ) ∣ (b : ℤ) ↔ 2 ∣ b := by norm_cast
  rw [hpp, h2b]
  tauto

theorem n_dvd_t_sub {n ti tj pi pj : ℕ} (hci : (ti : ℤ) ≡ 1 - pi [ZMOD 2 * n])
    (hcj : (tj : ℤ) ≡ 1 - pj [ZMOD 2 * n]) (hpi : (pi : ℤ) ≡ -1 [ZMOD n])
    (hpj : (pj : ℤ) ≡ -1 [ZMOD n]) : (n : ℤ) ∣ (tj : ℤ) - ti := by
  have h1 := hcj.sub hci
  have a := (dvd_mul_left (n : ℤ) 2).trans h1.dvd
  have e : (tj : ℤ) - ti = -(((1 - (pj : ℤ)) - (1 - pi)) - (tj - ti)) +
      ((-1 - (pj : ℤ)) - (-1 - pi)) := by ring
  rw [e]
  exact dvd_add (dvd_neg.mpr a) (dvd_sub hpj.dvd hpi.dvd)

theorem odd_int_not_two_dvd {u : ℤ} (hu : Odd u) : ¬ (2 : ℤ) ∣ u := by
  rw [← even_iff_two_dvd, Int.not_even_iff_odd]; exact hu

/-- `2^(a+1) ∣ b 2^a u` with `u` odd forces `b` even. -/
theorem two_dvd_of_pow {a : ℕ} {b u : ℤ} (hu : Odd u) (h : (2 : ℤ) ^ (a + 1) ∣ b * (2 ^ a * u)) :
    (2 : ℤ) ∣ b := by
  rw [pow_succ, show b * (2 ^ a * u) = (b * u) * 2 ^ a by ring, mul_comm ((2 : ℤ) ^ a) 2] at h
  have h' := (mul_dvd_mul_iff_right (pow_ne_zero a (two_ne_zero : (2 : ℤ) ≠ 0))).mp h
  rcases Int.prime_two.dvd_mul.mp h' with h1 | h1
  · exact h1
  · exact absurd h1 (odd_int_not_two_dvd hu)

/-- Case `n ≡ 2 (mod 4)`. -/
theorem pair_two {n gi gj ti tj vi vj b : ℕ} (hn2 : n % 4 = 2) (hgi0 : 0 < gi)
    (hgi : 2 ^ vi ∣ gi) (hgj : 2 ^ vj ∣ gj)
    (hgim : ∀ w, 2 ^ w ∣ gi → w ≤ vi) (hgjm : ∀ w, 2 ^ w ∣ gj → w ≤ vj)
    (hodd : ∀ e, e ∣ gi → Odd e → Nat.Coprime e n)
    (hti : gi ∣ ti) (htj : gj ∣ tj) (hnt : (n : ℤ) ∣ (tj : ℤ) - ti)
    (hui : ∃ u, Odd u ∧ ti = 2 ^ vi * u) (huj : ∃ u, Odd u ∧ tj = 2 ^ vj * u) :
    ti * b ≡ tj * b [MOD Nat.gcd (n * gi) (n * gj)] ↔ vi = vj ∨ 2 ∣ b := by
  obtain ⟨ui, hui, rfl⟩ := hui
  obtain ⟨uj, huj, rfl⟩ := huj
  rw [Nat.gcd_mul_left, Nat.modEq_iff_dvd]
  set d := Nat.gcd gi gj with hd
  obtain ⟨e, he, hde⟩ : ∃ o, Odd o ∧ d = 2 ^ padicValNat 2 d * o :=
    exists_two_pow_mul_odd (gcd_pos_ne hgi0 (b := gj))
  set w := padicValNat 2 d
  have hdgi : d ∣ gi := Nat.gcd_dvd_left gi gj
  have hdgj : d ∣ gj := Nat.gcd_dvd_right gi gj
  have hwi : w ≤ vi := hgim w ((Dvd.intro e hde.symm).trans hdgi)
  have hwj : w ≤ vj := hgjm w ((Dvd.intro e hde.symm).trans hdgj)
  have hmin : min vi vj ≤ w := by
    have h1 : 2 ^ (min vi vj) ∣ d := Nat.dvd_gcd ((pow_dvd_pow 2 (min_le_left _ _)).trans hgi)
      ((pow_dvd_pow 2 (min_le_right _ _)).trans hgj)
    rw [hde] at h1
    exact le_of_two_pow_dvd he h1
  have hecop : Nat.Coprime e n := hodd e ((Dvd.intro_left _ hde.symm).trans hdgi) he
  have heti : (e : ℤ) ∣ ((2 ^ vi * ui : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (((Dvd.intro_left _ hde.symm).trans hdgi).trans hti)
  have hetj : (e : ℤ) ∣ ((2 ^ vj * uj : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (((Dvd.intro_left _ hde.symm).trans hdgj).trans htj)
  set T : ℤ := ((2 ^ vj * uj : ℕ) : ℤ) - ((2 ^ vi * ui : ℕ) : ℤ) with hT
  have hXe : (((2 ^ vj * uj) * b : ℕ) : ℤ) - (((2 ^ vi * ui) * b : ℕ) : ℤ) = (b : ℤ) * T := by
    rw [hT]; push_cast; ring
  rw [hXe]
  obtain ⟨r, hr⟩ : ∃ r, n = 2 * r := ⟨n / 2, by omega⟩
  have hrodd : Odd r := Nat.odd_iff.mpr (by omega)
  have huio : Odd (ui : ℤ) := (Int.odd_coe_nat ui).mpr hui
  have hujo : Odd (uj : ℤ) := (Int.odd_coe_nat uj).mpr huj
  constructor
  · intro h
    by_cases hv : vi = vj
    · exact Or.inl hv
    right
    have h2 : (2 : ℤ) ^ (w + 1) ∣ (b : ℤ) * T := by
      refine dvd_trans ?_ h
      rw [hde, hr]
      exact ⟨r * e, by push_cast; ring⟩
    have hb : (2 : ℤ) ∣ (b : ℤ) := by
      rcases Nat.lt_or_gt_of_ne hv with hlt | hlt
      · have hw : w = vi := by have := min_eq_left hlt.le; omega
        rw [hw] at h2
        apply two_dvd_of_pow (a := vi) (u := (2 : ℤ) ^ (vj - vi) * uj - ui) _ (by
          have e1 : T = 2 ^ vi * ((2 : ℤ) ^ (vj - vi) * uj - ui) := by
            rw [hT]; push_cast
            rw [mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
          rwa [← e1])
        have hev : Even ((2 : ℤ) ^ (vj - vi) * uj) :=
          (Int.even_pow.mpr ⟨⟨1, by norm_num⟩, by omega⟩).mul_right _
        exact hev.sub_odd huio
      · have hw : w = vj := by have := min_eq_right hlt.le; omega
        rw [hw] at h2
        apply two_dvd_of_pow (a := vj) (u := uj -(2 : ℤ) ^ (vi - vj) * ui) _ (by
          have e1 : T = 2 ^ vj * ((uj : ℤ) - (2 : ℤ) ^ (vi - vj) * ui) := by
            rw [hT]; push_cast
            rw [mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
          rwa [← e1])
        have hev : Even ((2 : ℤ) ^ (vi - vj) * ui) :=
          (Int.even_pow.mpr ⟨⟨1, by norm_num⟩, by omega⟩).mul_right _
        exact hujo.sub_even hev
    exact_mod_cast hb
  · intro h
    rw [hde]
    apply dvd_of_odd_part he hecop
    · exact dvd_mul_of_dvd_right (dvd_sub hetj heti) _
    · -- `n 2^w = 2^(w+1) r`
      have hcop : IsCoprime ((2 : ℤ) ^ (w + 1)) (r : ℤ) := by
        apply IsCoprime.pow_left
        have : IsCoprime ((2 : ℕ) : ℤ) (r : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr hrodd)
        exact_mod_cast this
      have hrX : (r : ℤ) ∣ (b : ℤ) * T := by
        have : (r : ℤ) ∣ (n : ℤ) := ⟨2, by rw [hr]; push_cast; ring⟩
        exact dvd_mul_of_dvd_right (this.trans hnt) _
      have h2X : (2 : ℤ) ^ (w + 1) ∣ (b : ℤ) * T := by
        rcases h with hv | hb
        · subst hv
          have hw : w = vi := by have := min_self vi; omega
          rw [hw]
          have hevd : Even ((uj : ℤ) - ui) := hujo.sub_odd huio
          obtain ⟨s, hs⟩ := hevd
          have e1 : T = 2 ^ (vi + 1) * s := by
            rw [hT]; push_cast
            rw [pow_succ]; linear_combination (2 : ℤ) ^ vi * hs
          rw [e1]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
        · obtain ⟨c, hc⟩ := hb
          have hTw : (2 : ℤ) ^ w ∣ T := by
            rw [hT]; push_cast
            exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow 2 hwj) _)
              (dvd_mul_of_dvd_left (pow_dvd_pow 2 hwi) _)
          obtain ⟨s, hs⟩ := hTw
          rw [hs, hc, pow_succ]
          exact ⟨c * s, by push_cast; ring⟩
      have := hcop.mul_dvd h2X hrX
      convert this using 1
      rw [hr]; push_cast; ring

end Arith

end DucciI
