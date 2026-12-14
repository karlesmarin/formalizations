/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.FourEven
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Int.Basic

/-!
# Ducci I: universal period and first rotation for n = 4

For `n = 4` and `m = p^l` with `p ≡ 3 (mod 4)`, let `t` be the odd part of `ord_{p^l}(2)`. The
universal period is `8t` and the first exponent producing a nonidentity rotation is `2t`.

## Main results

* `DucciI.cor_first`: the universal period of `ℤ_{p^l}^4` is `8t` and the first nonidentity rotation occurs at exponent `2t`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciI

theorem sq_eq_one_zmod {p l : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (x : ZMod (p ^ l))
    (hx : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  have hdvd : ((p : ℤ) ^ l) ∣ (a - 1) * (a + 1) := by
    have : ((a - 1) * (a + 1) : ℤ) = a ^ 2 - 1 := by ring
    rw [this]
    have h0 : ((a ^ 2 - 1 : ℤ) : ZMod (p ^ l)) = 0 := by push_cast; rw [hx]; ring
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 - 1) (p ^ l)).mp h0
    simpa using this
  by_cases h1 : (p : ℤ) ∣ a - 1
  · have h2 : ¬ (p : ℤ) ∣ a + 1 := by
      intro h2
      have : (p : ℤ) ∣ 2 := by
        have := dvd_sub h2 h1
        simpa using (by ring_nf at this ⊢; simpa using this : (p : ℤ) ∣ 2)
      have h2' : p ∣ 2 := by exact_mod_cast this
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2')
    have hcop : IsCoprime ((p : ℤ) ^ l) (a + 1) :=
      (hpz.irreducible.coprime_iff_not_dvd.mpr h2).pow_left
    have := hcop.dvd_of_dvd_mul_right hdvd
    left
    have h3 : (((a - 1 : ℤ)) : ZMod (p ^ l)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using this
    push_cast at h3
    exact sub_eq_zero.mp h3
  · have hcop : IsCoprime ((p : ℤ) ^ l) (a - 1) :=
      (hpz.irreducible.coprime_iff_not_dvd.mpr h1).pow_left
    have := hcop.dvd_of_dvd_mul_left hdvd
    right
    have h3 : (((a + 1 : ℤ)) : ZMod (p ^ l)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using this
    push_cast at h3
    exact eq_neg_of_add_eq_zero_left h3


theorem four_not_dvd_order {p l : ℕ} [NeZero (p ^ l)] (hp : p.Prime) (hp3 : p % 4 = 3)
    (hl : 1 ≤ l) (hm : Odd (p ^ l)) : ¬ 4 ∣ orderOf (2 : ZMod (p ^ l)) := by
  intro h4
  have hdvd : orderOf (2 : ZMod (p ^ l)) ∣ Nat.totient (p ^ l) := by
    let u := (two_isUnit hm).unit
    have hu : orderOf u = orderOf (2 : ZMod (p ^ l)) := by rw [← orderOf_units]; rfl
    rw [← hu, ← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  have h4' : 4 ∣ Nat.totient (p ^ l) := h4.trans hdvd
  rw [Nat.totient_prime_pow hp (by omega)] at h4'
  have hpodd : Odd p := by rw [Nat.odd_iff]; omega
  have hcop : Nat.Coprime 4 (p ^ (l - 1)) := by
    have : Nat.Coprime 2 p := hpodd.coprime_two_left
    simpa using Nat.Coprime.pow 2 (l - 1) this
  have := hcop.dvd_of_dvd_mul_left h4'
  have hp1 : 1 ≤ p := hp.one_lt.le
  omega

/-- For `n = 4`, `m = p^l`, `p ≡ 3 (mod 4)`, and `t` the odd part of `ord_{p^l}(2)` (that is, `ord = 2^a t` with `t` odd): the universal period is `8t` and the first exponent producing a nonidentity rotation is `2t`. -/
theorem cor_first {p l : ℕ} [NeZero (p ^ l)] (hp : p.Prime) (hp3 : p % 4 = 3) (hl : 1 ≤ l)
    {t a : ℕ} (ht : Odd t) (hL : orderOf (2 : ZMod (p ^ l)) = 2 ^ a * t) :
    maxPer (p ^ l) 4 = 8 * t ∧
    IsLeast {α : ℕ | 0 < α ∧ ∃ β : ℤ, (∃ v ∈ cycleSubgroup (p ^ l) 4, shiftZPow β v ≠ v) ∧
      ∀ v ∈ cycleSubgroup (p ^ l) 4, (map^[α]) v = shiftZPow β v} (2 * t) := by
  have hpodd : Odd p := by rw [Nat.odd_iff]; omega
  have hm : Odd (p ^ l) := hpodd.pow
  have hm1 : 1 < p ^ l := by
    have : 3 ≤ p := by omega
    calc 1 < p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ l := Nat.pow_le_pow_right (by omega) hl
  have hp2 : p ≠ 2 := by omega
  have h4 := four_not_dvd_order hp hp3 hl hm
  obtain ⟨E, hE⟩ := exists_E hm
  have hEpos : 0 < E := hE.1.1
  have hne1 := neg_one_ne_one hm hm1
  obtain ⟨hA, hB, hC⟩ := E_vs_order hm hm1 hE
  have hEt : E = t := by
    rcases hE.1.2 with h1 | h1
    · have hLE := hB h1
      rcases a with _ | _ | a
      · simpa using hLE.symm.trans hL
      · exfalso
        have h2t : orderOf (2 : ZMod (p ^ l)) = 2 * t := by simpa using hL
        have hpow : ((2 : ZMod (p ^ l)) ^ t) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, ← h2t]; exact pow_orderOf_eq_one _
        rcases sq_eq_one_zmod hp hp2 _ hpow with h | h
        · have := orderOf_le_of_pow_eq_one ht.pos h
          omega
        · have := (hC.mp ⟨t, h⟩)
          rw [h1] at this
          exact hne1 this.symm
      · exfalso
        apply h4
        rw [hL]
        exact ⟨2 ^ a * t, by ring⟩
    · have hLE := hA h1
      rcases a with _ | _ | a
      · exfalso
        obtain ⟨s, hs⟩ := ht
        simp at hL
        omega
      · simp at hL; omega
      · exfalso
        apply h4
        rw [hL]
        exact ⟨2 ^ a * t, by ring⟩
  subst hEt
  set δ : ℕ := if (2 : ZMod (p ^ l)) ^ E = -1 then 1 else 0 with hδ
  obtain ⟨hfirst, -, -, -, -⟩ := thm_four hm hm1 hE hδ
  have hcodd : Odd (E + 2 * δ) := by
    obtain ⟨s, hs⟩ := ht; exact ⟨s + δ, by omega⟩
  obtain ⟨s, hs⟩ := hcodd
  have hcc : ((E + 2 * δ : ℕ) : ℤ) * ((E + 2 * δ : ℕ) : ℤ) = 4 * ((s : ℤ) * s + s) + 1 := by
    rw [hs]; push_cast; ring
  have hcop4 : IsCoprime (4 : ℤ) ((E + 2 * δ : ℕ) : ℤ) :=
    ⟨-((s : ℤ) * s + s), ((E + 2 * δ : ℕ) : ℤ), by linear_combination hcc⟩
  refine ⟨?_, ?_⟩
  · -- periodo universal
    have hrel0 : ∀ α : ℕ, (∀ v ∈ cycleSubgroup (p ^ l) 4, (map^[α]) v = v) ↔ 8 * E ∣ α := by
      intro α
      rw [show (∀ v ∈ cycleSubgroup (p ^ l) 4, (map^[α]) v = v) ↔
          (∀ v ∈ cycleSubgroup (p ^ l) 4, (map^[α]) v = shiftZPow 0 v) by simp [shiftZPow_zero]]
      rw [rel_iff_E hm hm1 hE]
      have hcast : ((E : ℤ) + 2 * (if (2 : ZMod (p ^ l)) ^ E = -1 then 1 else 0)) =
          ((E + 2 * δ : ℕ) : ℤ) := by rw [hδ]; split_ifs <;> simp
      rw [hcast]
      constructor
      · rintro ⟨j, rfl, hj⟩
        have hj' : ((4 : ℤ)) ∣ (j : ℤ) * ((E + 2 * δ : ℕ) : ℤ) := by
          unfold Int.ModEq at hj
          omega
        have h4j : (4 : ℤ) ∣ (j : ℤ) := hcop4.dvd_of_dvd_mul_right hj'
        obtain ⟨q, hq⟩ := Int.natCast_dvd_natCast.mp h4j
        exact ⟨q, by rw [hq]; ring⟩
      · rintro ⟨q, rfl⟩
        refine ⟨4 * q, by ring, ?_⟩
        unfold Int.ModEq
        have : ((4 * q : ℕ) : ℤ) * ((E + 2 * δ : ℕ) : ℤ) = 4 * ((q : ℤ) * ((E + 2 * δ : ℕ) : ℤ)) := by
          push_cast; ring
        rw [this]; omega
    have := relation_id_iff_maxPer_dvd (p ^ l) 4
    apply Nat.dvd_antisymm
    · exact (this (8 * E)).mp ((hrel0 _).mpr dvd_rfl)
    · exact (hrel0 _).mp ((this _).mpr dvd_rfl)
  · refine ⟨⟨by omega, ((E + 2 * δ : ℕ) : ℤ), ?_, ?_⟩, ?_⟩
    · refine ⟨W (1 : ZMod (p ^ l)) 0, W10_mem hm, ?_⟩
      have : Fact (1 < p ^ l) := ⟨hm1⟩
      rcases shiftZPow_W_cases (((E + 2 * δ : ℕ)) : ℤ) (1 : ZMod (p ^ l)) 0 with
        ⟨h0, hs0⟩ | ⟨h1, hs0⟩ | ⟨h2, hs0⟩ | ⟨h3, hs0⟩
      · omega
      · rw [hs0, Ne, W_eq_iff]; simp
      · omega
      · rw [hs0, Ne, W_eq_iff]; simp
    · intro v hv
      have := hfirst v hv
      rw [this]; push_cast; rfl
    · rintro α ⟨hα, β, -, h⟩
      obtain ⟨j, hj, -⟩ := (rel_iff_E hm hm1 hE α β).mp h
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; simp at hj; omega
        · exact h0
      rw [hj]
      calc 2 * E = 2 * 1 * E := by ring
        _ ≤ 2 * j * E := by gcongr

end DucciI
