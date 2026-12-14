/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Plane

/-!
# Two rotations and a triangular block of order three

The unitaries of order two are inserted in each pair of coordinates. The identities preserve the
singular values by means of explicit unitary factors. The first step chooses a diagonal value and
the second works only in the remaining block.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Boundary
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

open scoped ComplexOrder

abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

def tri (a b c u v w : ℂ) : M3 := !![a,u,v; 0,b,w; 0,0,c]
def origin (r s t : ℝ) : M3 := tri r s t 0 0 0

def Form (r s t : ℝ) (M : M3) :=
  ∃ P Q : M3, Pᴴ*P = 1 ∧ Qᴴ*Q = 1 ∧ P * origin r s t * Q = M

namespace Plane

def top (P : Plane) : M3 := !![P.p,P.q,0;P.u,P.v,0;0,0,1]
def bottom (P : Plane) : M3 := !![1,0,0;0,P.p,P.q;0,P.u,P.v]

theorem top_iso (P : Plane) : P.topᴴ*P.top = 1 := by
  apply mul_eq_one_comm.mp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [top,Matrix.mul_apply,Fin.sum_univ_succ,
      P.first,P.second,P.cross,P.flip]

theorem bottom_iso (P : Plane) : P.bottomᴴ*P.bottom = 1 := by
  apply mul_eq_one_comm.mp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bottom,Matrix.mul_apply,Fin.sum_univ_succ,
      P.first,P.second,P.cross,P.flip]

end Plane

variable {r s t : ℝ} {a b c u v w : ℂ}

theorem orth_comp {P Q : M3} (hp : Pᴴ * P = 1) (hq : Qᴴ*Q = 1) :
    (P*Q)ᴴ*(P*Q) = 1 := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Pᴴ,hp,Matrix.one_mul,hq]

namespace Form

theorem transform {M : M3} (h : Form r s t M) {U V : M3} (hu : Uᴴ*U = 1)
    (hv : Vᴴ*V = 1) : Form r s t (U*M*V) := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := h
  exact ⟨U*P,Q*V,orth_comp hu hp,orth_comp hq hv,by simp only [Matrix.mul_assoc]⟩

theorem start (hr : 0 < r) (hs : 0 < s) (ha : a ≠ 0)
    (hm : s^2 ≤ ‖a‖^2 ∧ ‖a‖^2 ≤ r^2 ∨ r^2 ≤ ‖a‖^2 ∧ ‖a‖^2 ≤ s^2)
    (hp : ‖a‖^2 * ‖b‖^2 = r^2 * s^2) (t : ℝ) :
    ∃ z, Form r s t (tri a b t z 0 0) := by
  obtain ⟨P,Q,e,f,g⟩ := plane_pair hr hs ha hm hp
  refine ⟨P.p*r*Q.q + P.q*s*Q.v,P.top,Q.top,P.top_iso,Q.top_iso,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Plane.top,origin,tri,Matrix.mul_apply,Fin.sum_univ_succ,e,f,g]

theorem finish {x y : ℝ} (h : Form r s t (tri a x y u 0 0)) (hx : 0 < x)
    (hy : 0 < y) (hb : b ≠ 0)
    (hm : y^2 ≤ ‖b‖^2 ∧ ‖b‖^2 ≤ x^2 ∨ x^2 ≤ ‖b‖^2 ∧ ‖b‖^2 ≤ y^2)
    (hp : ‖b‖^2 * ‖c‖^2 = x^2 * y^2) :
    ∃ z₁ z₂ z₃, Form r s t (tri a b c z₁ z₂ z₃) := by
  obtain ⟨P,Q,e,f,g⟩ := plane_pair hx hy hb hm hp
  have hh := h.transform P.bottom_iso Q.bottom_iso
  refine ⟨u*Q.p,u*Q.q,P.p*x*Q.q + P.q*y*Q.v,?_⟩
  have he : P.bottom * tri a x y u 0 0 * Q.bottom =
      tri a b c (u*Q.p) (u*Q.q) (P.p*x*Q.q + P.q*y*Q.v) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Plane.bottom,tri,Matrix.mul_apply,Fin.sum_univ_succ,e,f,g]
  exact he ▸ hh

end Form
end GHUX.Boundary
