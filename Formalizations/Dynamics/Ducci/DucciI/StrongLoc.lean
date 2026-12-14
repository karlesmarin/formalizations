/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.Lift1
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Ducci I: local data at a prime power for the strong-closure proposition

Auxiliary module of the formalization accompanying the paper: it records what the listed lemmas
prove, and is not offered as a faithful formalization of any numbered statement of the paper. For
`n` even and a prime `p ≡ -1 (mod n)`, the identity `D^φ(p^l) = H^(-p^(l-1))` on `K(ℤ_{p^l}^n)` and
the local data (periods and shifts) used to assemble the strong-closure proposition; for `4 ∣ n` one
has `v₂(p - 1) = 1`.

## Main results

* `DucciI.local_rel`: `D^φ(p^l) = H^(-p^(l-1))` on `K(ℤ_{p^l}^n)` for `p ≡ -1 (mod n)`
* `DucciI.local_data`: local data at a factor `p^l` of the strong-closure proposition
* `DucciI.v2_eq_one`: if `4 ∣ n` and `p ≡ -1 (mod n)` then `v₂(p - 1) = 1`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciI

section TwoAdic

theorem le_of_two_pow_dvd {w v O : ℕ} (hO : Odd O) (h : 2 ^ w ∣ 2 ^ v * O) : w ≤ v := by
  by_contra hlt
  push Not at hlt
  have h1 : 2 ^ v * 2 ∣ 2 ^ v * O :=
    (pow_dvd_pow 2 hlt).trans h |> fun h' => by rwa [← pow_succ]
  have := Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
  exact (Nat.not_even_iff_odd.mpr hO) (even_iff_two_dvd.mpr this)

theorem padicValNat_two_pow_mul_odd {a o : ℕ} (ho : Odd o) : padicValNat 2 (2 ^ a * o) = a := by
  have ho0 : o ≠ 0 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ho) ⟨0, rfl⟩
  rw [padicValNat.mul (by positivity) ho0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (fun h => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h)),
    add_zero]

theorem exists_two_pow_mul_odd {x : ℕ} (hx : x ≠ 0) : ∃ o, Odd o ∧ x = 2 ^ padicValNat 2 x * o := by
  obtain ⟨e, o, ho, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx 2 (by norm_num)
  have hoo : Odd o := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp ho)
  exact ⟨o, hoo, by rw [padicValNat_two_pow_mul_odd hoo]⟩

end TwoAdic

section Local

variable {n p l : ℕ} [NeZero p]

theorem shift_order (hn : Even n) (hn3 : 3 ≤ n) (hp : p.Prime) (hpn : ¬ p ∣ n) (hl : 1 ≤ l)
    (j : ℤ) : Rel (p ^ l) n 0 j ↔ (n : ℤ) ∣ j := by
  constructor
  · intro h
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let v : Fin n → ZMod (p ^ l) := Pi.single i0 1 + Pi.single i1 1
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hone : (1 : ZMod (p ^ l)) ≠ 0 := by
      have : Fact (1 < p ^ l) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
      exact one_ne_zero
    have hvK : v ∈ cycleSubgroup (p ^ l) n := by
      have hK := (cor_K hn hp hpn hl).1
      have hs : altSum v = 0 := by
        rw [altSum_add]
        simp only [altSum_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, i0, i1]
        simp
      exact (Set.ext_iff.mp hK v).mpr hs
    have hfix : shiftZPow j v = v := by
      have := h v hvK
      rw [Function.iterate_zero_apply] at this
      exact this.symm
    have hv1 : ∀ x : Fin n, v x ≠ 0 → x.val = 0 ∨ x.val = 1 := by
      intro x hx
      by_contra hc
      push Not at hc
      apply hx
      have hx0 : x ≠ i0 := fun h => hc.1 (by rw [h])
      have hx1 : x ≠ i1 := fun h => hc.2 (by rw [h])
      simp [v, hx0, hx1]
    have hn0 : (0 : ℤ) < n := by omega
    have hr0 := Int.emod_nonneg j hn0.ne'
    have hrn := Int.emod_lt_of_pos j hn0
    have hA := congrFun hfix i0
    rw [shiftZPow_apply_mk] at hA
    have hB := congrFun hfix i1
    rw [shiftZPow_apply_mk] at hB
    have hvi0 : v i0 = 1 := by simp [v, h01]
    have hvi1 : v i1 = 1 := by simp [v, h01.symm]
    have hA' := hv1 _ (by rw [hA, hvi0]; exact hone)
    have hB' := hv1 _ (by rw [hB, hvi1]; exact hone)
    simp only [i0, i1, Nat.cast_zero, zero_add, Nat.cast_one] at hA' hB'
    have hmod1 : (1 + j) % (n : ℤ) = (1 + j % n) % n := by
      rw [Int.add_emod, Int.add_emod 1 (j % n), Int.emod_emod]
    rw [hmod1] at hB'
    apply Int.dvd_of_emod_eq_zero
    rcases hA' with h0 | h0
    · omega
    · exfalso
      have hr : j % (n : ℤ) = 1 := by omega
      rw [hr, show (1 : ℤ) + 1 = 2 from rfl, Int.emod_eq_of_lt (by norm_num) (by omega)] at hB'
      omega
  · rintro ⟨k, rfl⟩
    exact rel_zero_n_mul _ k

/-- Theorem A on `K(ℤ_{p^l}^n)`: `D^φ(p^l) = H^(-p^(l-1))`. -/
theorem local_rel (hn1 : 1 ≤ n) (hp : p.Prime) (hmod : (p : ℤ) ≡ -1 [ZMOD n]) (hl : 1 ≤ l) :
    Rel (p ^ l) n ((p - 1) * p ^ (l - 1)) (-((p : ℤ) ^ (l - 1))) := by
  intro v hv
  have := ext_identity hn1 hp le_rfl hl (by rwa [pow_one]) v hv
  rwa [pow_one] at this

omit [NeZero p] in
theorem n_dvd_succ (hmod : (p : ℤ) ≡ -1 [ZMOD n]) : n ∣ p + 1 := by
  have := hmod.symm.dvd
  rw [sub_neg_eq_add] at this
  exact_mod_cast this

omit [NeZero p] in
theorem prime_not_dvd (hp : p.Prime) (hmod : (p : ℤ) ≡ -1 [ZMOD n]) : ¬ p ∣ n := fun h => by
  have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp (h.trans (n_dvd_succ hmod))
  exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

/-- Local data for a factor `p^l` of `prop:strong`. -/
theorem local_data (hn : Even n) (hn4 : 4 ≤ n) (hp : p.Prime) (hmod : (p : ℤ) ≡ -1 [ZMOD n])
    (hl : 1 ≤ l) :
    ∃ t g : ℕ, Rel (p ^ l) n t 1 ∧ maxPer (p ^ l) n = n * g ∧ g ∣ t ∧
      (∀ e, e ∣ g → Odd e → Nat.Coprime e n) ∧
      (t : ℤ) ≡ 1 - p [ZMOD 2 * n] ∧
      2 ^ padicValNat 2 (p - 1) ∣ g ∧ (∀ w, 2 ^ w ∣ g → w ≤ padicValNat 2 (p - 1)) ∧
      1 ≤ padicValNat 2 (p - 1) ∧
      ∃ u : ℕ, Odd u ∧ t = 2 ^ padicValNat 2 (p - 1) * u := by
  have hnp1 : n ∣ p + 1 := n_dvd_succ hmod
  have hp1 := hp.one_lt
  have hpn : ¬ p ∣ n := fun h => by
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp (h.trans hnp1)
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := Nat.le_of_dvd (by norm_num) hnp1
    omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  set φ := (p - 1) * p ^ (l - 1) with hφ
  set c : ℤ := -((p : ℤ) ^ (l - 1)) with hc
  set x : ℕ := (c % n).toNat with hxdef
  have hn0 : (0 : ℤ) < n := by omega
  have hx : (x : ℤ) = c % n := Int.toNat_of_nonneg (Int.emod_nonneg c hn0.ne')
  have hrel0 : Rel (p ^ l) n φ c := local_rel (by omega) hp hmod hl
  have hsq : (p : ℤ) ^ 2 ≡ 1 [ZMOD n] := by
    have := hmod.pow 2; simpa using this
  have hcc : c * c ≡ 1 [ZMOD n] := by
    have h1 := hsq.pow (l - 1)
    rw [one_pow, ← pow_mul, mul_comm, pow_mul, sq] at h1
    rw [hc, neg_mul_neg]; exact h1
  have hxc : (x : ℤ) ≡ c [ZMOD n] := by rw [hx]; exact Int.mod_modEq c n
  -- `D^t = H`
  have ht1 : Rel (p ^ l) n (x * φ) 1 := by
    have := rel_mul hrel0 x
    exact rel_congr ((hxc.mul_right c).trans hcc) this
  -- order of `D^φ`
  have hord : ∀ k : ℕ, maxPer (p ^ l) n ∣ φ * k ↔ n ∣ k := by
    intro k
    have hk := rel_mul hrel0 k
    rw [← rel_zero_iff, mul_comm φ k]
    have e1 : Rel (p ^ l) n (k * φ) 0 ↔ Rel (p ^ l) n 0 ((k : ℤ) * c) := by
      constructor
      · intro h0
        have := rel_shift_eq hk h0
        simpa using this
      · intro h0
        have := rel_add hk (rel_zero_zmul h0 (-1))
        simpa using this
    rw [e1, shift_order hn (by omega) hp hpn hl]
    constructor
    · intro h
      have h2 : (n : ℤ) ∣ (k : ℤ) * c * c := dvd_mul_of_dvd_left h c
      have h3 : (n : ℤ) ∣ (k : ℤ) * (c * c - 1) := dvd_mul_of_dvd_right hcc.symm.dvd k
      have h4 : (n : ℤ) ∣ (k : ℤ) * c * c - (k : ℤ) * (c * c - 1) := dvd_sub h2 h3
      have e : (k : ℤ) * c * c - (k : ℤ) * (c * c - 1) = k := by ring
      rw [e] at h4
      exact_mod_cast h4
    · intro h
      exact dvd_mul_of_dvd_left (by exact_mod_cast h) c
  -- `P = n g`
  have hφpos : 0 < φ := Nat.mul_pos (by omega) (pow_pos hp.pos _)
  set P := maxPer (p ^ l) n with hP
  set g := Nat.gcd P φ with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hφpos
  obtain ⟨P', hP'⟩ : g ∣ P := Nat.gcd_dvd_left P φ
  obtain ⟨φ', hφ'⟩ : g ∣ φ := Nat.gcd_dvd_right P φ
  have hcop : Nat.Coprime P' φ' := by
    have := Nat.coprime_div_gcd_div_gcd (m := P) (n := φ) hg0
    rw [← hg] at this
    have e1 : P / g = P' := by rw [hP']; exact Nat.mul_div_cancel_left _ hg0
    have e2 : φ / g = φ' := by rw [hφ']; exact Nat.mul_div_cancel_left _ hg0
    rwa [e1, e2] at this
  have hP'n : ∀ k, P' ∣ k ↔ n ∣ k := by
    intro k
    rw [← hord k, hP', hφ', mul_assoc, Nat.mul_dvd_mul_iff_left hg0, hcop.dvd_mul_left]
  have hP'eq : P' = n := Nat.dvd_antisymm ((hP'n n).mpr dvd_rfl) ((hP'n P').mp dvd_rfl)
  have hφ'odd : Odd φ' := by
    have hc' : Nat.Coprime φ' n := by rw [← hP'eq]; exact hcop.symm
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    have h2 : 2 ∣ Nat.gcd φ' n := Nat.dvd_gcd (even_iff_two_dvd.mp hev) (even_iff_two_dvd.mp hn)
    rw [hc'] at h2
    omega
  -- 2-adic decomposition of `p - 1`
  obtain ⟨o, ho, hpo⟩ := exists_two_pow_mul_odd (show p - 1 ≠ 0 by omega)
  set v := padicValNat 2 (p - 1) with hv
  have hO : Odd (o * p ^ (l - 1)) := ho.mul (hpodd.pow)
  have hφ2 : φ = 2 ^ v * (o * p ^ (l - 1)) := by rw [hφ, hpo]; ring
  have hxodd : Odd x := by
    rw [← Int.odd_coe_nat, hx, Int.odd_iff, Int.emod_emod_of_dvd c (by exact_mod_cast even_iff_two_dvd.mp hn)]
    rw [← Int.odd_iff, hc]
    exact ((Int.odd_coe_nat p).mpr hpodd).pow.neg
  refine ⟨x * φ, g, ht1, by rw [hP', hP'eq, mul_comm], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right P φ) x
  · -- odd divisors of `g` are coprime to `n`
    intro e he heo
    apply Nat.coprime_of_dvd
    intro q hq hqe hqn
    have hqφ : q ∣ φ := hqe.trans (he.trans (Nat.gcd_dvd_right P φ))
    have hqp1 : q ∣ p + 1 := hqn.trans hnp1
    rcases (Nat.Prime.dvd_mul hq).mp hqφ with h | h
    · have h2 : q ∣ 2 := by
        have : p + 1 = (p - 1) + 2 := by omega
        rw [this] at hqp1
        exact (Nat.dvd_add_right h).mp hqp1
      have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
      subst hq2
      exact (Nat.not_even_iff_odd.mpr heo) (even_iff_two_dvd.mpr hqe)
    · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
      subst hqp
      have : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).mp hqp1
      exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  · -- `t ≡ 1 - p (mod 2n)`
    obtain ⟨y, hy⟩ := (hsq.pow (l - 1)).symm.dvd
    obtain ⟨z, hz⟩ := hpodd
    rw [Int.modEq_iff_dvd]
    refine ⟨z * y + (c / n) * z * (p : ℤ) ^ (l - 1), ?_⟩
    have hxe : (x : ℤ) = c - n * (c / n) := by rw [hx, Int.emod_def]
    have hp1' : ((p - 1 : ℕ) : ℤ) = 2 * z := by rw [Nat.cast_sub (by omega)]; push_cast; omega
    push_cast
    rw [hφ, Nat.cast_mul, Nat.cast_pow, hp1', hxe, hc]
    have hpz : (p : ℤ) = 2 * z + 1 := by exact_mod_cast hz
    rw [one_pow, ← pow_mul] at hy
    have hpp : (p : ℤ) ^ (l - 1) * (p : ℤ) ^ (l - 1) = (p : ℤ) ^ (2 * (l - 1)) := by
      rw [← pow_add, two_mul]
    linear_combination ((2 : ℤ) * z) * hpp + (2 * z) * hy + (-1 : ℤ) * hpz
  · -- `2^v ∣ g`
    have h1 : 2 ^ v ∣ g * φ' := by rw [← hφ', hφ2]; exact dvd_mul_right _ _
    exact (Nat.Coprime.pow_left v (Nat.coprime_two_left.mpr hφ'odd)).dvd_of_dvd_mul_right h1
  · intro w hw
    exact le_of_two_pow_dvd hO (hφ2 ▸ hw.trans (Nat.gcd_dvd_right P φ))
  · by_contra h0
    have hv0 : v = 0 := by omega
    rw [hv0, pow_zero, one_mul] at hpo
    have hev : Even (p - 1) := by
      obtain ⟨z, hz⟩ := hpodd; exact ⟨z, by omega⟩
    exact (Nat.not_even_iff_odd.mpr ho) (hpo ▸ hev)
  · refine ⟨x * (o * p ^ (l - 1)), hxodd.mul hO, ?_⟩
    rw [hφ2]; ring

omit [NeZero p] in
/-- If `4 ∣ n` and `p ≡ -1 (mod n)` then `v₂(p - 1) = 1`. -/
theorem v2_eq_one (hp : p.Prime) (hmod : (p : ℤ) ≡ -1 [ZMOD n]) (h4 : 4 ∣ n) :
    padicValNat 2 (p - 1) = 1 := by
  have hnp1 : n ∣ p + 1 := n_dvd_succ hmod
  have h4p : 4 ∣ p + 1 := h4.trans hnp1
  have hp1 := hp.one_lt
  have : p - 1 = 2 ^ 1 * ((p - 1) / 2) := by omega
  rw [this, padicValNat_two_pow_mul_odd]
  rw [Nat.odd_iff]; omega

end Local

end DucciI
