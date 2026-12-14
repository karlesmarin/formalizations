/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeMoments

/-!
# Exact projection up to the eighth power moment

The active walks of three and four edges are computed and the symmetry of the matrix is used for
the even moments six and eight. The recurrence uses the same ordering of sites as RingMatrix.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Matrix RingMatrix Point

def row3 (p : Point) : Site → ℂ
  | .inr 0 => (p.f : ℂ)^3 * ((p.m : ℂ)^3 + (p.m : ℂ)*(p.q : ℂ)^2 + (p.m : ℂ)/16)
  | .inr 1 => (p.f : ℂ)^3 * (2*(p.m : ℂ)*(p.q : ℂ) + (p.m : ℂ)*(p.r : ℂ)/4)
  | .inr 2 => (p.f : ℂ)^3 * (-(p.m : ℂ)*(p.q : ℂ)*(p.t : ℂ))
  | _ => 0

def row4 (p : Point) : Site → ℂ
  | .inl 0 => (p.f : ℂ)^4 * ((p.m : ℂ)^4 + (p.m : ℂ)^2*(p.q : ℂ)^2 + (p.m : ℂ)^2/16)
  | .inl 1 => (p.f : ℂ)^4 * ((p.m : ℂ)^3/4 + (p.m : ℂ)*(p.q : ℂ)^2/4 + 2*(p.m : ℂ)*(p.q : ℂ)*(p.r : ℂ) + (p.m : ℂ)*(p.r : ℂ)^2/4 + (p.m : ℂ)/64)
  | .inl 2 => (p.f : ℂ)^4 * ((p.m : ℂ)^3*(p.q : ℂ) + (p.m : ℂ)*(p.q : ℂ)^3 + (p.m : ℂ)*(p.q : ℂ)*(p.t : ℂ)^2 + 65*(p.m : ℂ)*(p.q : ℂ)/16 + (p.m : ℂ)*(p.r : ℂ)/2)
  | .inl 3 => (p.f : ℂ)^4 * (-2*(p.m : ℂ)*(p.q : ℂ)*(p.t : ℂ))
  | .inl 6 => (p.f : ℂ)^4 * (2*(p.m : ℂ)*(p.q : ℂ)*(p.t : ℂ) + (p.m : ℂ)*(p.r : ℂ)*(p.t : ℂ)/4)
  | _ => 0

set_option maxHeartbeats 1400000 in
theorem cubeRow (p : Point) (j : Site) :
    (physicalMatrix p ^ 3) (Sum.inl 0) j = row3 p j := by
  rw [show (3:ℕ) = 2+1 by decide, pow_succ, Matrix.mul_apply]
  simp_rw [squareRow]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  rcases j with i|i
  all_goals fin_cases i <;>
    simp [physicalMatrix,model,Propagator.mass,coupling,bond,GHUX.Sparse.value,rsite,
      RingMatrix.p,Point.mass,cross,H,row3] <;> ring

set_option maxHeartbeats 1400000 in
theorem fourthRow (p : Point) (j : Site) :
    (physicalMatrix p ^ 4) (Sum.inl 0) j = row4 p j := by
  rw [show (4:ℕ) = 3+1 by decide, pow_succ, Matrix.mul_apply]
  simp_rw [cubeRow]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  rcases j with i|i
  all_goals fin_cases i <;>
    simp [physicalMatrix,model,Propagator.mass,coupling,bond,GHUX.Sparse.value,rsite,
      RingMatrix.p,row3,row4] <;> ring

private theorem flipPower (p : Point) (n : ℕ) (i : Site) :
    (physicalMatrix p ^ n) i (Sum.inl 0) = (physicalMatrix p ^ n) (Sum.inl 0) i := by
  have eq : (physicalMatrix p ^ n)ᵀ = physicalMatrix p ^ n := by
    rw [Matrix.transpose_pow,physSymmetric]
  exact congrFun (congrFun eq (Sum.inl 0)) i

theorem sixthMoment (p : Point) :
    (physicalMatrix p ^ 6) (Sum.inl 0) (Sum.inl 0) = ((p.mass * p.geom3 : ℝ) : ℂ) := by
  rw [show physicalMatrix p ^ 6 = (physicalMatrix p ^ 3)^2 by rw [← pow_mul],
    pow_two,Matrix.mul_apply]
  simp_rw [flipPower p 3, cubeRow]
  simp only [Fintype.sum_sum_type,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  simp [row3,Point.mass,H,geom3,g,W0,U,angle]
  have h : (p.q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.qp.ne'
  field_simp
  ring

theorem eighthMoment (p : Point) :
    (physicalMatrix p ^ 8) (Sum.inl 0) (Sum.inl 0) = ((p.mass * p.geom4 : ℝ) : ℂ) := by
  rw [show physicalMatrix p ^ 8 = (physicalMatrix p ^ 4)^2 by rw [← pow_mul],
    pow_two,Matrix.mul_apply]
  simp_rw [flipPower p 4, fourthRow]
  simp only [Fintype.sum_sum_type,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  simp [row4,Point.mass,H,geom4,g,W0,W1,U,V,angle]
  have h : (p.q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.qp.ne'
  field_simp
  ring

end
end GHUX.Probe
