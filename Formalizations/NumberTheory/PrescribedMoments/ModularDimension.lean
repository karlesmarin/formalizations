/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.NumberTheory.PrescribedMoments.DegreeCount
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# The monomials of weight `k` count a space of modular forms

`dim M_{2k}(SL₂(ℤ)) = #{(a, b) ∈ ℕ² | 2a + 3b = k}`: the number of monomials of the power sum
`s_k` at `e₁ = 0` is the dimension of the space of modular forms of weight
`2k` and level one. It is Mathlib's dimension formula read through `P3d.card_degreePairs`; the
substitution `e₂ = -3E₄`, `e₃ = 2E₆` and the equality of that number with `deg Q_k + 1` are not
formalized.

## Main results

* `P3d.rank_modularForm_eq_card_degreePairs`.
* `P3d.rank_modularForm_eq_one_iff`: for `k ≥ 3`, `dim M_{2k} = 1` iff `k ∈ {3, 4, 5, 7}`.

## References

* C. Marín, *Subsets of F_p with two prescribed moments, Part II: every exponent*, Zenodo (2026),
  doi:10.5281/zenodo.22886543, Proposition `prop:modular`.
-/

@[expose] public section

open Finset
open scoped MatrixGroups ModularForm

namespace P3d

/-- **Proposition `prop:modular`**: `dim M_{2k} = #{(a, b) | 2a + 3b = k}`. -/
theorem rank_modularForm_eq_card_degreePairs (k : ℕ) :
    Module.rank ℂ (ModularForm 𝒮ℒ ((2 * k : ℕ) : ℤ)) = ((degreePairs k).card : ℕ) := by
  rw [ModularForm.dimension_level_one (2 * k) (even_two_mul k), card_degreePairs]
  have h : 2 * k ≡ 2 [MOD 12] ↔ k % 6 = 1 := by
    unfold Nat.ModEq
    omega
  have hd : 2 * k / 12 = k / 6 := by omega
  simp only [h, hd]
  split_ifs <;> simp

/-- For `k ≥ 3`, `dim M_{2k} = 1` exactly for `k ∈ {3, 4, 5, 7}`. -/
theorem rank_modularForm_eq_one_iff {k : ℕ} (hk : 3 ≤ k) :
    Module.rank ℂ (ModularForm 𝒮ℒ ((2 * k : ℕ) : ℤ)) = 1 ↔ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 7 := by
  rw [rank_modularForm_eq_card_degreePairs, Nat.cast_eq_one, card_degreePairs_eq_one_iff hk]

end P3d
