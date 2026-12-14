/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.Three2

/-!
# Ducci I: length three, arithmetic of the first returns

Auxiliary module of the formalization accompanying the paper: it records what the listed lemmas
prove, and is not offered as a faithful formalization of any numbered statement of the paper.
Divisibility of `(4^e-1)/3` by `u` in terms of `ord_{3u}(4)`, and the equivalence between
`3 ∤ ord_{3u}(4)` and `3 ∤ u`, `3 ∤ ord_u(2)`.

## Main results

* `DucciI.dvd_cN_iff_order`: `u ∣ (4^e-1)/3` iff `ord_{3u}(4) ∣ e`
* `DucciI.three_dvd_order_iff`: `3 ∤ ord_{3u}(4)` iff `3 ∤ u` and `3 ∤ ord_u(2)`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciI

theorem pow4_eq_one_iff (n e : ℕ) : (4 : ZMod n) ^ e = 1 ↔ 4 ^ e ≡ 1 [MOD n] := by
  have : ((4 ^ e : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) ↔ 4 ^ e ≡ 1 [MOD n] :=
    ZMod.natCast_eq_natCast_iff _ _ _
  simpa [Nat.cast_pow] using this

theorem dvd_cN_iff (u e : ℕ) : u ∣ cN e ↔ 4 ^ e ≡ 1 [MOD 3 * u] := by
  have h1 : 1 ≤ 4 ^ e := Nat.one_le_pow _ _ (by norm_num)
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' h1, ← three_mul_cN]
  constructor
  · intro h; exact Nat.mul_dvd_mul_left 3 h
  · intro h; exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h

theorem exists_pos_dvd_cN {u : ℕ} (hu : Odd u) : ∃ f : ℕ, 0 < f ∧ u ∣ cN f := by
  have hc : Nat.Coprime 4 (3 * u) := by
    apply Nat.Coprime.mul_right (by decide)
    have : Nat.Coprime 2 u := hu.coprime_two_left
    simpa using Nat.Coprime.pow_left 2 this
  have h4 : 4 ^ Nat.totient (3 * u) ≡ 1 [MOD 3 * u] := Nat.ModEq.pow_totient hc
  have hpos : 0 < Nat.totient (3 * u) := Nat.totient_pos.mpr (by have := hu.pos; omega)
  exact ⟨Nat.totient (3 * u), hpos, (dvd_cN_iff u _).mpr h4⟩

/-- `u ∣ (4^e-1)/3` if and only if `ord_{3u}(4) ∣ e`. -/
theorem dvd_cN_iff_order {u : ℕ} (_hu : Odd u) (e : ℕ) :
    u ∣ cN e ↔ orderOf (4 : ZMod (3 * u)) ∣ e := by
  rw [dvd_cN_iff, orderOf_dvd_iff_pow_eq_one, pow4_eq_one_iff]

theorem order_pos {u : ℕ} (hu : Odd u) : 0 < orderOf (4 : ZMod (3 * u)) := by
  obtain ⟨f, hf, hdvd⟩ := exists_pos_dvd_cN hu
  exact Nat.pos_of_dvd_of_pos ((dvd_cN_iff_order hu f).mp hdvd) hf

/-- Arithmetic part: `3 ∤ w` is equivalent to `3 ∤ u` and `3 ∤ ord_u(2)`. -/
theorem three_dvd_order_iff {u : ℕ} (hu : Odd u) :
    ¬ 3 ∣ orderOf (4 : ZMod (3 * u)) ↔ ¬ 3 ∣ u ∧ ¬ 3 ∣ orderOf (2 : ZMod u) := by
  have hu0 : 0 < u := hu.pos
  have : NeZero u := ⟨hu0.ne'⟩
  by_cases h3 : 3 ∣ u
  · -- 3 | u: 9 | 3u y ord_9(4) = 3
    have h9 : 9 ∣ 3 * u := by obtain ⟨t, rfl⟩ := h3; exact ⟨t, by ring⟩
    have hpow : (4 : ZMod (3 * u)) ^ orderOf (4 : ZMod (3 * u)) = 1 := by
      apply pow_orderOf_eq_one
    have hpow9 : (4 : ZMod 9) ^ orderOf (4 : ZMod (3 * u)) = 1 := by
      have h := congrArg (ZMod.castHom h9 (ZMod 9)) hpow
      rw [map_pow, map_one] at h
      have h4 : ZMod.castHom h9 (ZMod 9) (4 : ZMod (3 * u)) = 4 := map_ofNat _ 4
      rwa [h4] at h
    have hord9 : orderOf (4 : ZMod 9) = 3 := by
      apply orderOf_eq_prime (by decide) (by decide)
    have : 3 ∣ orderOf (4 : ZMod (3 * u)) := by
      have := orderOf_dvd_of_pow_eq_one hpow9
      rwa [hord9] at this
    simp [this, h3]
  · simp only [h3, not_false_eq_true, true_and]
    have hc : Nat.Coprime 3 u := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3
    -- ord_{3u}(4) = ord_u(4)
    have h3e : ∀ e : ℕ, 4 ^ e ≡ 1 [MOD 3] := fun e => by
      simpa using Nat.ModEq.pow e (show 4 ≡ 1 [MOD 3] by decide)
    have hiff : ∀ e, (4 : ZMod (3 * u)) ^ e = 1 ↔ (4 : ZMod u) ^ e = 1 := by
      intro e
      rw [pow4_eq_one_iff, pow4_eq_one_iff, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
      exact ⟨fun h => h.2, fun h => ⟨h3e e, h⟩⟩
    have hw : orderOf (4 : ZMod (3 * u)) = orderOf (4 : ZMod u) := by
      apply Nat.dvd_antisymm
      · rw [orderOf_dvd_iff_pow_eq_one, hiff]; exact pow_orderOf_eq_one _
      · rw [orderOf_dvd_iff_pow_eq_one, ← hiff]; exact pow_orderOf_eq_one _
    rw [hw]
    have h4 : orderOf (4 : ZMod u) = orderOf ((2 : ZMod u) ^ 2) :=
      congrArg orderOf (by norm_num : (4 : ZMod u) = 2 ^ 2)
    have h5 : orderOf ((2 : ZMod u) ^ 2) = orderOf (2 : ZMod u) / Nat.gcd (orderOf (2 : ZMod u)) 2 :=
      orderOf_pow' _ (by norm_num)
    rw [h4, h5]
    generalize orderOf (2 : ZMod u) = o
    have hg : Nat.gcd o 2 = 1 ∨ Nat.gcd o 2 = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right o 2)
    rcases hg with hg | hg
    · rw [hg]; simp
    · have h2 : 2 ∣ o := hg ▸ Nat.gcd_dvd_left o 2
      obtain ⟨o', rfl⟩ := h2
      rw [hg]; omega

end DucciI
