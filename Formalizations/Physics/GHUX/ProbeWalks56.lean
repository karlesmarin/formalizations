/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeWalks

/-!
# Active powers of orders 5 and 6

Expands the entries of the active row by sparse recurrence. The identities are verified over all
real parameters.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Matrix RingMatrix Point

def row5 (p : Point) : Site → ℂ
  | .inr 0 => (p.f : ℂ)^5 * ((p.m : ℂ)^5 + 2*(p.m : ℂ)^3*(p.q : ℂ)^2 + (p.m : ℂ)^3/8 + (p.m : ℂ)*(p.q : ℂ)^4 + (p.m : ℂ)*(p.q : ℂ)^2*(p.t : ℂ)^2 + 33*(p.m : ℂ)*(p.q : ℂ)^2/8 + (p.m : ℂ)*(p.q : ℂ)*(p.r : ℂ) + (p.m : ℂ)*(p.r : ℂ)^2/16 + (p.m : ℂ)/256)
  | .inr 1 => (p.f : ℂ)^5 * (2*(p.m : ℂ)^3*(p.q : ℂ) + (p.m : ℂ)^3*(p.r : ℂ)/4 + 2*(p.m : ℂ)*(p.q : ℂ)^3 + (p.m : ℂ)*(p.q : ℂ)^2*(p.r : ℂ)/4 + 2*(p.m : ℂ)*(p.q : ℂ)*(p.r : ℂ)^2 + 4*(p.m : ℂ)*(p.q : ℂ)*(p.t : ℂ)^2 + 65*(p.m : ℂ)*(p.q : ℂ)/8 + (p.m : ℂ)*(p.r : ℂ)^3/4 + (p.m : ℂ)*(p.r : ℂ)*(p.t : ℂ)^2/4 + 65*(p.m : ℂ)*(p.r : ℂ)/64)
  | .inr 2 => (p.f : ℂ)^5 * (-(p.m : ℂ)^3*(p.q : ℂ)*(p.t : ℂ) - (p.m : ℂ)*(p.q : ℂ)^3*(p.t : ℂ) - (p.m : ℂ)*(p.q : ℂ)*(p.t : ℂ)^3 - 129*(p.m : ℂ)*(p.q : ℂ)*(p.t : ℂ)/16 - (p.m : ℂ)*(p.r : ℂ)*(p.t : ℂ)/2)
  | .inr 3 => (p.f : ℂ)^5 * (2*(p.m : ℂ)*(p.q : ℂ)*(p.t : ℂ)^2)
  | .inr 5 => (p.f : ℂ)^5 * (4*(p.m : ℂ)*(p.q : ℂ)*(p.t : ℂ) + (p.m : ℂ)*(p.r : ℂ)*(p.t : ℂ)/2)
  | _ => 0

set_option maxHeartbeats 1600000 in
theorem activeRow5 (p : Point) (j : Site) :
    (physicalMatrix p ^ 5) (Sum.inl 0) j = row5 p j := by
  rw [show physicalMatrix p ^ 5 = physicalMatrix p ^ 4 * physicalMatrix p by rw [← pow_succ],
    Matrix.mul_apply]
  simp_rw [fourthRow]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  rcases j with i|i
  all_goals fin_cases i <;>
    simp [physicalMatrix,model,Propagator.mass,coupling,bond,GHUX.Sparse.value,rsite,
      RingMatrix.p,row4,row5] <;> ring

def row6 (p : Point) : Site → ℂ
  | .inl 0 => (p.f : ℂ)^6 * ((p.m : ℂ)^6 + 2*(p.m : ℂ)^4*(p.q : ℂ)^2 + (p.m : ℂ)^4/8 + (p.m : ℂ)^2*(p.q : ℂ)^4 + (p.m : ℂ)^2*(p.q : ℂ)^2*(p.t : ℂ)^2 + 33*(p.m : ℂ)^2*(p.q : ℂ)^2/8 + (p.m : ℂ)^2*(p.q : ℂ)*(p.r : ℂ) + (p.m : ℂ)^2*(p.r : ℂ)^2/16 + (p.m : ℂ)^2/256)
  | .inl 1 => (p.f : ℂ)^6 * ((p.m : ℂ)^5/4 + (p.m : ℂ)^3*(p.q : ℂ)^2/2 + 2*(p.m : ℂ)^3*(p.q : ℂ)*(p.r : ℂ) + (p.m : ℂ)^3*(p.r : ℂ)^2/4 + (p.m : ℂ)^3/32 + (p.m : ℂ)*(p.q : ℂ)^4/4 + 2*(p.m : ℂ)*(p.q : ℂ)^3*(p.r : ℂ) + (p.m : ℂ)*(p.q : ℂ)^2*(p.r : ℂ)^2/4 + (p.m : ℂ)*(p.q : ℂ)^2*(p.t : ℂ)^2/4 + 33*(p.m : ℂ)*(p.q : ℂ)^2/32 + 2*(p.m : ℂ)*(p.q : ℂ)*(p.r : ℂ)^3 + 4*(p.m : ℂ)*(p.q : ℂ)*(p.r : ℂ)*(p.t : ℂ)^2 + 67*(p.m : ℂ)*(p.q : ℂ)*(p.r : ℂ)/8 + (p.m : ℂ)*(p.r : ℂ)^4/4 + (p.m : ℂ)*(p.r : ℂ)^2*(p.t : ℂ)^2/4 + 33*(p.m : ℂ)*(p.r : ℂ)^2/32 + (p.m : ℂ)/1024)
  | .inl 2 => (p.f : ℂ)^6 * ((p.m : ℂ)^5*(p.q : ℂ) + 2*(p.m : ℂ)^3*(p.q : ℂ)^3 + (p.m : ℂ)^3*(p.q : ℂ)*(p.t : ℂ)^2 + 33*(p.m : ℂ)^3*(p.q : ℂ)/8 + (p.m : ℂ)^3*(p.r : ℂ)/2 + (p.m : ℂ)*(p.q : ℂ)^5 + 2*(p.m : ℂ)*(p.q : ℂ)^3*(p.t : ℂ)^2 + 65*(p.m : ℂ)*(p.q : ℂ)^3/8 + 3*(p.m : ℂ)*(p.q : ℂ)^2*(p.r : ℂ)/2 + 65*(p.m : ℂ)*(p.q : ℂ)*(p.r : ℂ)^2/16 + (p.m : ℂ)*(p.q : ℂ)*(p.t : ℂ)^4 + 257*(p.m : ℂ)*(p.q : ℂ)*(p.t : ℂ)^2/16 + 4161*(p.m : ℂ)*(p.q : ℂ)/256 + (p.m : ℂ)*(p.r : ℂ)^3/2 + (p.m : ℂ)*(p.r : ℂ)*(p.t : ℂ)^2 + 65*(p.m : ℂ)*(p.r : ℂ)/32)
  | .inl 3 => (p.f : ℂ)^6 * (-2*(p.m : ℂ)^3*(p.q : ℂ)*(p.t : ℂ) - 2*(p.m : ℂ)*(p.q : ℂ)^3*(p.t : ℂ) - 4*(p.m : ℂ)*(p.q : ℂ)*(p.t : ℂ)^3 - 129*(p.m : ℂ)*(p.q : ℂ)*(p.t : ℂ)/8 - (p.m : ℂ)*(p.r : ℂ)*(p.t : ℂ))
  | .inl 4 => (p.f : ℂ)^6 * (4*(p.m : ℂ)*(p.q : ℂ)*(p.t : ℂ)^2)
  | .inl 5 => (p.f : ℂ)^6 * (-4*(p.m : ℂ)*(p.q : ℂ)*(p.t : ℂ)^2 - (p.m : ℂ)*(p.r : ℂ)*(p.t : ℂ)^2/2)
  | .inl 6 => (p.f : ℂ)^6 * (2*(p.m : ℂ)^3*(p.q : ℂ)*(p.t : ℂ) + (p.m : ℂ)^3*(p.r : ℂ)*(p.t : ℂ)/4 + 2*(p.m : ℂ)*(p.q : ℂ)^3*(p.t : ℂ) + (p.m : ℂ)*(p.q : ℂ)^2*(p.r : ℂ)*(p.t : ℂ)/4 + 2*(p.m : ℂ)*(p.q : ℂ)*(p.r : ℂ)^2*(p.t : ℂ) + 4*(p.m : ℂ)*(p.q : ℂ)*(p.t : ℂ)^3 + 129*(p.m : ℂ)*(p.q : ℂ)*(p.t : ℂ)/8 + (p.m : ℂ)*(p.r : ℂ)^3*(p.t : ℂ)/4 + (p.m : ℂ)*(p.r : ℂ)*(p.t : ℂ)^3/4 + 129*(p.m : ℂ)*(p.r : ℂ)*(p.t : ℂ)/64)
  | .inr 3 => (p.f : ℂ)^6 * (2*(p.b : ℂ)*(p.m : ℂ)*(p.q : ℂ)*(p.t : ℂ)^2)
  | _ => 0

set_option maxHeartbeats 1600000 in
theorem activeRow6 (p : Point) (j : Site) :
    (physicalMatrix p ^ 6) (Sum.inl 0) j = row6 p j := by
  rw [show physicalMatrix p ^ 6 = physicalMatrix p ^ 5 * physicalMatrix p by rw [← pow_succ],
    Matrix.mul_apply]
  simp_rw [activeRow5]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  rcases j with i|i
  all_goals fin_cases i <;>
    simp [physicalMatrix,model,Propagator.mass,coupling,bond,GHUX.Sparse.value,rsite,
      RingMatrix.p,row5,row6] <;> ring

end
end GHUX.Probe
