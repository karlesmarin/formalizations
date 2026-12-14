/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbePhysical

/-!
# First moments of the portal

The first two even moments and the norm outside the return are obtained. The starting point is the
physical matrix with the two insertions.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Matrix RingMatrix Propagator Point

theorem physSymmetric (p : Point) : (physicalMatrix p)ᵀ = physicalMatrix p := by
  ext i j : 1
  rcases i with i|i <;> rcases j with j|j <;>
    simp [physicalMatrix,model,Propagator.mass, Matrix.diagonal_apply, eq_comm] <;>
    split_ifs with h <;> simp [h]

theorem squareSymmetric (p : Point) : (physicalMatrix p ^ 2)ᵀ = physicalMatrix p ^ 2 := by
  rw [pow_two, Matrix.transpose_mul, physSymmetric]

private theorem physicalRowZero (p : Point) (j : Site) :
    physicalMatrix p (Sum.inl 0) j =
      if j = Sum.inr 0 then (p.f : ℂ) * p.m else 0 := by
  rcases j with i|i
  all_goals fin_cases i <;>
    simp [physicalMatrix, model, Propagator.mass, coupling, bond, GHUX.Sparse.value, RingMatrix.p]

theorem squareRow (p : Point) (j : Site) :
    (physicalMatrix p ^ 2) (Sum.inl 0) j =
      if j = Sum.inl 0 then (p.mass : ℂ) else
      if j = Sum.inl 1 then (p.cross : ℂ) else
      if j = Sum.inl 2 then ((p.f^2*p.m*p.q : ℝ) : ℂ) else 0 := by
  rw [pow_two, Matrix.mul_apply]
  simp_rw [physicalRowZero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rcases j with i|i
  all_goals fin_cases i <;>
    simp [physicalMatrix,model,Propagator.mass,coupling,bond,GHUX.Sparse.value,
      rsite,Point.mass,cross,H] <;> ring

theorem fourthMoment (p : Point) :
    (physicalMatrix p ^ 4) (Sum.inl 0) (Sum.inl 0) = ((p.mass * p.g : ℝ) : ℂ) := by
  rw [show (4 : ℕ) = 2*2 by decide, pow_mul, pow_two, Matrix.mul_apply]
  have sym (i : Site) : (physicalMatrix p ^ 2) i (Sum.inl 0) =
      (physicalMatrix p ^ 2) (Sum.inl 0) i := by
    exact congrFun (congrFun (squareSymmetric p) (Sum.inl 0)) i
  simp_rw [sym, squareRow]
  simp only [Fintype.sum_sum_type,Fin.sum_univ_succ, Finset.univ_eq_empty,Finset.sum_empty]
  simp [Point.mass,g,H,cross]
  ring

end
end GHUX.Probe
