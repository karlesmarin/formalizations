/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# GHU X: converse direction of the dipole cancellation

If z_1+z_2+z_3 = 0 and the real numbers H_j are all equal, then the dipole sum of H_j z_j vanishes.
The auxiliary counterexample shows that the forward direction needs the hypothesis J != 0 (z =
(1,0,-1), H = (0,1,0)). The forward direction itself is not formalized.

## Main results

* `ghux_dipolo_converse`: H constant and sum z_j = 0 imply sum H_j z_j = 0
* `ghux_aux_dipolo_counterexample`: without J != 0 the forward direction fails

## References

* C. Marín, *Neutrino Masses and Majorana Phases in a Five-Site Inverse Seesaw*, Zenodo (2026), doi:10.5281/zenodo.25189922, `pr:dipolo`.
-/

@[expose] public section

theorem ghux_aux_dipolo_counterexample :
    ∃ (z : Fin 3 → ℂ) (H : Fin 3 → ℝ),
      (z 0 + z 1 + z 2 = 0) ∧
      (z 0 ≠ z 1 ∧ z 1 ≠ z 2 ∧ z 0 ≠ z 2) ∧
      (∑ j, (H j : ℂ) * z j = 0) ∧
      ¬ (H 0 = H 1 ∧ H 1 = H 2) := by
  refine ⟨![1, 0, -1], ![0, 1, 0], ?_⟩
  norm_num [Fin.sum_univ_succ]

theorem ghux_dipolo_converse (z : Fin 3 → ℂ) (H : Fin 3 → ℝ)
    (hsum : z 0 + z 1 + z 2 = 0) (h01 : H 0 = H 1) (h12 : H 1 = H 2) :
    ∑ j, (H j : ℂ) * z j = 0 := by
  calc
    ∑ j, (H j : ℂ) * z j = (H 2 : ℂ) * (z 0 + z 1 + z 2) := by
      simp [Fin.sum_univ_succ, h01, h12, mul_add, add_assoc]
    _ = 0 := by rw [hsum, mul_zero]
