/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FarError

/-!
# Exact weights and scale of the far readings

The linear formula of the divided difference is deduced from the Lagrange basis. When the
reciprocal nodes are divided by L, the weight on each unnormalized reading is multiplied by L
raised to n+1.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Far

open Polynomial

theorem linearCoefficient {n : ℕ} (x : Fin (n+1) → ℝ) (inj : Function.Injective x) (f : ℝ → ℝ) :
    (interpolateAt x f).coeff n =
      ∑ i, f (x i) * (∏ j ∈ Finset.univ.erase i, (x i-x j))⁻¹ := by
  unfold interpolateAt
  rw [Lagrange.interpolate_apply, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_C_mul]
  have hi' := Lagrange.natDegree_basis (v := x) inj.injOn hi
  simp only [Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel] at hi'
  have e := Lagrange.leadingCoeff_basis (v := x) inj.injOn hi
  rw [Polynomial.leadingCoeff,hi'] at e
  rw [e]
  rfl

noncomputable def readingWeight {n : ℕ} (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
  (x i * ∏ j ∈ Finset.univ.erase i, (x i - x j))⁻¹

theorem weightDilation {n : ℕ} {L : ℝ} (x : Fin (n+1) → ℝ)
    (i : Fin (n+1)) :
    readingWeight (fun j => x j / L) i = L^(n+1)*readingWeight x i := by
  unfold readingWeight
  simp only [← sub_div, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel]
  rw [div_mul_div_comm, ← pow_succ', inv_div, div_eq_mul_inv]

end GHUX.Far
