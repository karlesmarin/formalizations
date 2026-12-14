/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeIdentGeometry

/-!
# Injectivity of the probe on the physical box

The first four even moments and the crossed reading determine the geometry. The two corrections of
orders fourteen and sixteen fix both insertions on the whole box.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Matrix RingMatrix Point

namespace SameGeometry

variable {p z : Point} (e : SameGeometry p z)
include e

theorem sameBaseline : physicalMatrix (withoutInsertions p) = physicalMatrix (withoutInsertions z) := by
  simp only [physicalMatrix, withoutInsertions, e.ff,e.mm,e.qq,e.rr,e.tt]

theorem sameEll : p.ell = z.ell := by simp only [ell,e.qq,e.tt]

theorem sameA : p.A = z.A := by simp only [A,e.mm,e.qq,e.tt,e.rr]
theorem sameB : p.B = z.B := by simp only [B,e.tt,e.rr,e.qq]
theorem sameE : p.E = z.E := by simp only [Point.E,e.sameA,e.tt,e.sameB]
theorem sameCore : p.core = z.core := by simp only [core,tailH,e.mm,e.qq,e.rr,e.tt]

end SameGeometry

theorem physicalIdentifies (p z : Point)
    (crossEq : measuredCross p = measuredCross z)
    (m1 : realMoment p 2 = realMoment z 2)
    (m2 : realMoment p 4 = realMoment z 4)
    (m3 : realMoment p 6 = realMoment z 6)
    (m4 : realMoment p 8 = realMoment z 8)
    (m7 : realMoment p 14 = realMoment z 14)
    (m8 : realMoment p 16 = realMoment z 16) : p = z := by
  have geo := physicalGeometry p z crossEq m1 m2 m3 m4
  have base (j : ℕ) : realMoment (withoutInsertions p) j = realMoment (withoutInsertions z) j := by
    rw [realMoment,realMoment,geo.sameBaseline]
  have ma : p.mass = z.mass := by rwa [measureFirst,measureFirst] at m1
  have f7 := (normalizedEven p).1
  have f8 := (normalizedEven p).2
  rw [m7,base 14, ma,geo.ff,geo.sameEll,(normalizedEven z).1] at f7
  rw [m8,base 16, ma,geo.ff,geo.sameEll,(normalizedEven z).2] at f8
  have er : z.res = p.res := by
    unfold F8 at f8
    rw [geo.sameE,← f7] at f8
    linarith
  have bound := p.both z
  simp only [joint,gap,diff,← f7,geo.sameA,er,geo.sameCore,geo.sameB,sub_self,abs_zero,
    add_zero,mul_zero] at bound
  have x : p.X = z.X := sub_eq_zero.mp (abs_eq_zero.mp (by
    linarith [abs_nonneg (p.X-z.X),abs_nonneg (p.Y-z.Y),abs_nonneg (p.Z-z.Z)]))
  have y : p.Y = z.Y := sub_eq_zero.mp (abs_eq_zero.mp (by
    linarith [abs_nonneg (p.X-z.X),abs_nonneg (p.Y-z.Y),abs_nonneg (p.Z-z.Z)]))
  have bb : p.b = z.b := (sq_eq_sq₀ p.hb.1 z.hb.1).mp x
  have ss : p.s = z.s := (sq_eq_sq₀ p.sp z.sp).mp y
  have aa : p.a = z.a := by unfold s at ss; rw [bb] at ss; linarith
  cases p
  cases z
  congr <;> first | exact geo.ff | exact geo.mm | exact geo.qq | exact geo.rr | exact geo.tt

end
end GHUX.Probe
