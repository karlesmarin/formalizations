/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeOdd
public import Formalizations.Physics.GHUX.RingBridge
public import Mathlib.Tactic.FinCases

/-!
# The probe and the first moment of the physical matrix

Checks the two elements of M² that define the portal and the crossed probe. The physical units
are included and the modulus of the probe is taken.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Matrix RingMatrix Propagator Point

def physicalMatrix (p : Point) : Matrix Site Site ℂ :=
  (p.f : ℂ) • model p.m p.t p.q p.r p.a p.b

private theorem initialRow (p : Point) (j : Site) :
    physicalMatrix p (Sum.inl 0) j =
      if j = Sum.inr 0 then (p.f : ℂ) * p.m else 0 := by
  rcases j with i|i
  all_goals fin_cases i <;>
    simp [physicalMatrix, model, Propagator.mass, coupling, bond, GHUX.Sparse.value, RingMatrix.p]

private theorem columnZero (p : Point) :
    physicalMatrix p (Sum.inr 0) (Sum.inl 0) = (p.f : ℂ) * p.m := by
  simp [physicalMatrix, model, Propagator.mass, coupling, bond, GHUX.Sparse.value]

private theorem columnProbe (p : Point) :
    physicalMatrix p (Sum.inr 0) (Sum.inl 1) = (p.f : ℂ) / 4 := by
  simp [physicalMatrix, model, Propagator.mass, coupling, bond, GHUX.Sparse.value, div_eq_mul_inv]

theorem massSquare (p : Point) :
    (physicalMatrix p ^ 2) (Sum.inl 0) (Sum.inl 0) = (p.mass : ℂ) := by
  rw [pow_two, Matrix.mul_apply]
  simp_rw [initialRow, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, columnZero, Point.mass, H,
    Complex.ofReal_mul, Complex.ofReal_pow]
  ring

theorem crossSquare (p : Point) :
    (physicalMatrix p ^ 2) (Sum.inl 0) (Sum.inl 1) = (p.cross : ℂ) := by
  rw [pow_two, Matrix.mul_apply]
  simp_rw [initialRow, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, columnProbe, cross, H,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

theorem probeRead (p : Point) :
    ‖(physicalMatrix p ^ 2) (Sum.inl 0) (Sum.inl 1)‖ = p.cross := by
  rw [crossSquare,Complex.norm_real,Real.norm_eq_abs,abs_of_pos]
  unfold cross H
  have := p.fp
  have := p.hm.1
  positivity

end
end GHUX.Probe
