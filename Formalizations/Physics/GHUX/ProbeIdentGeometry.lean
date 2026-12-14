/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeMeasure

/-!
# Uniqueness of the geometry with physical measurements

Obtains scale, portal and geometry from the crossed reading and four active moments. The only
nonlinear part of the comparison uses the bound proved for the angle on the whole box.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Point

structure SameGeometry (p z : Point) : Prop where
  ff : p.f = z.f
  mm : p.m = z.m
  qq : p.q = z.q
  rr : p.r = z.r
  tt : p.t = z.t

theorem physicalGeometry (p z : Point)
    (crossEq : measuredCross p = measuredCross z)
    (m1 : realMoment p 2 = realMoment z 2)
    (m2 : realMoment p 4 = realMoment z 4)
    (m3 : realMoment p 6 = realMoment z 6)
    (m4 : realMoment p 8 = realMoment z 8) : SameGeometry p z := by
  have H_eq : p.H = z.H := by rw [← measureScale p, ← measureScale z, crossEq,m1]
  have ff : p.f = z.f := (sq_eq_sq₀ p.fp.le z.fp.le).mp H_eq
  have ma : p.mass = z.mass := by rwa [measureFirst,measureFirst] at m1
  have mm : p.m = z.m := by
    apply (sq_eq_sq₀ p.hm.1.le z.hm.1.le).mp
    unfold mass at ma
    rw [H_eq] at ma
    exact mul_left_cancel₀ (sq_pos_of_pos z.fp).ne' ma
  have g : p.g = z.g := by
    rw [← (measureGeom p).1, ← (measureGeom z).1, m2,m1]
  have a3 : p.geom3 = z.geom3 := by
    rw [← (measureGeom p).2.1, ← (measureGeom z).2.1, m3,m1]
  have a4 : p.geom4 = z.geom4 := by
    rw [← (measureGeom p).2.2, ← (measureGeom z).2.2, m4,m1]
  have qq : p.q = z.q := by
    apply (sq_eq_sq₀ p.qp.le z.qp.le).mp
    rw [← qRead_eq p, ← qRead_eq z,g,ma,H_eq]
  have W0eq : p.W0 = z.W0 := by
    unfold geom3 at a3
    rw [g] at a3
    linarith
  have W1eq : p.W1 = z.W1 := by
    unfold geom4 at a4
    rw [g,W0eq] at a4
    linarith
  have Ueq : p.U = z.U := by
    unfold W0 at W0eq
    rw [H_eq,qq] at W0eq
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (sq_pos_of_pos z.fp).ne')
      (sq_pos_of_pos z.qp).ne') W0eq
  have Veq : p.V = z.V := by
    unfold W1 at W1eq
    rw [H_eq,qq] at W1eq
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (sq_pos_of_pos z.fp).ne')
      (sq_pos_of_pos z.qp).ne') W1eq
  have eqaux : p.aux = z.aux := by rw [aux,aux,Ueq,Veq]
  have b := p.angleControl z
  simp only [diff,eqaux,Ueq,qq,sub_self,abs_zero,mul_zero,add_zero] at b
  have angle : z.angle = p.angle := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm b (abs_nonneg _)))
  have rr : p.r = z.r := by rw [← p.rAngle,← z.rAngle,qq,angle]
  have tt : p.t = z.t := by
    apply (sq_eq_sq₀ p.tp.le z.tp.le).mp
    unfold U at Ueq
    rw [angle] at Ueq
    linarith
  exact ⟨ff,mm,qq,rr,tt⟩

end
end GHUX.Probe
