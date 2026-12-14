/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Dynamics.Ducci.DucciI.FourThm

/-!
# Ducci I: length four, E versus the order of 2

Auxiliary module of the formalization accompanying the paper: it records what the listed lemmas
prove, and is not offered as a faithful formalization of any numbered statement of the paper. The
exponent `E` equals `ord_m(2)/2` if `-1` is a power of `2` modulo `m`, and `ord_m(2)` otherwise.

## Main results

* `DucciI.E_vs_order`: `E = L/2` if `-1 ∈ ⟨2⟩` and `E = L` otherwise, with `L = ord_m(2)`

## References

* C. Marín, *Frobenius, Cyclic Shifts and the Arithmetic of H-Closed Ducci Sequences*, preprint (2026), no DOI yet; the numbered statements it lists are formalized in the modules of `DucciI`.
-/

@[expose] public section

open Papers.arxiv_2502_03345

namespace DucciI

section Ext

variable {m : ℕ} [NeZero m]

/-- `E = L/2` if `-1 ∈ ⟨2⟩` and `E = L` otherwise, with `L = ord_m(2)`. -/
theorem E_vs_order (hm : Odd m) (hm1 : 1 < m) {E : ℕ} (hE : IsLeast (pmSet m) E) :
    ((2 : ZMod m) ^ E = -1 → orderOf (2 : ZMod m) = 2 * E) ∧
    ((2 : ZMod m) ^ E = 1 → orderOf (2 : ZMod m) = E) ∧
    ((∃ k : ℕ, (2 : ZMod m) ^ k = -1) ↔ (2 : ZMod m) ^ E = -1) := by
  have hne1 := neg_one_ne_one hm hm1
  have hEpos : 0 < E := hE.1.1
  let u := (two_isUnit hm).unit
  have hLpos : 0 < orderOf (2 : ZMod m) := by
    have hfin : IsOfFinOrder u := isOfFinOrder_of_finite u
    have : orderOf u = orderOf (2 : ZMod m) := by
      rw [← orderOf_units]; rfl
    rw [← this]; exact orderOf_pos_iff.mpr hfin
  have hL1 : (2 : ZMod m) ^ orderOf (2 : ZMod m) = 1 := pow_orderOf_eq_one _
  have hLmem : orderOf (2 : ZMod m) ∈ pmSet m := ⟨hLpos, Or.inl hL1⟩
  have hEL : E ≤ orderOf (2 : ZMod m) := hE.2 hLmem
  have hcase1 : (2 : ZMod m) ^ E = 1 → orderOf (2 : ZMod m) = E := by
    intro h
    have := orderOf_le_of_pow_eq_one hEpos h
    omega
  have hcase2 : (2 : ZMod m) ^ E = -1 → orderOf (2 : ZMod m) = 2 * E := by
    intro h
    have h2E : (2 : ZMod m) ^ (2 * E) = 1 := by
      rw [pow_mul', h]; norm_num
    obtain ⟨s, hs⟩ := orderOf_dvd_of_pow_eq_one h2E
    rcases Nat.lt_or_ge s 2 with hlt | hge
    · interval_cases s
      · omega
      · omega
    · exfalso
      have hLE : orderOf (2 : ZMod m) ≤ E := by
        have : orderOf (2 : ZMod m) * 2 ≤ orderOf (2 : ZMod m) * s :=
          Nat.mul_le_mul_left _ hge
        omega
      have hEq : orderOf (2 : ZMod m) = E := le_antisymm hLE hEL
      rw [hEq] at hL1
      exact hne1 (h.symm.trans hL1)
  refine ⟨hcase2, hcase1, ⟨?_, fun h => ⟨E, h⟩⟩⟩
  rintro ⟨k, hk⟩
  rcases hE.1.2 with h | h
  · exfalso
    have hL := hcase1 h
    -- reduce k modulo L
    have hk' : (2 : ZMod m) ^ (k % E) = -1 := by
      have : (2 : ZMod m) ^ k = ((2 : ZMod m) ^ E) ^ (k / E) * (2 : ZMod m) ^ (k % E) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod k E]
      rw [this, h, one_pow, one_mul] at hk
      exact hk
    have hr0 : k % E ≠ 0 := by
      intro h0; rw [h0] at hk'; simp at hk'; exact hne1 hk'.symm
    have hrmem : k % E ∈ pmSet m := ⟨Nat.pos_of_ne_zero hr0, Or.inr hk'⟩
    have := hE.2 hrmem
    have := Nat.mod_lt k hEpos
    omega
  · exact h

end Ext

end DucciI
