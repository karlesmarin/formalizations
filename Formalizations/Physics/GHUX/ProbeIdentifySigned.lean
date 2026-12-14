/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeIdentify

/-!
# Injectivity of the probe with the odd readings

Identifies the insertions directly by the physical moments eleven and thirteen. The scale and the
coefficient of the path are deduced from the first four moments and the crossed reading.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Matrix RingMatrix Point

theorem physicalSigned (p z : Point)
    (crossEq : measuredCross p = measuredCross z)
    (m1 : realMoment p 2 = realMoment z 2)
    (m2 : realMoment p 4 = realMoment z 4)
    (m3 : realMoment p 6 = realMoment z 6)
    (m4 : realMoment p 8 = realMoment z 8)
    (l11 : realMoment p 11 = realMoment z 11)
    (l13 : realMoment p 13 = realMoment z 13) : p = z := by
  have geo := physicalGeometry p z crossEq m1 m2 m3 m4
  have ps : pathScale p = pathScale z := by simp only [pathScale,geo.mm,geo.qq,geo.tt]
  have nr : nextRatio p = nextRatio z := by simp only [nextRatio,geo.mm,geo.qq,geo.tt,geo.rr]
  have pos : 0 < pathScale z := by
    unfold pathScale
    have := z.tp
    have := z.qp
    have := z.hm.1
    positivity
  simp only [realMoment,oddEleven,Complex.ofReal_re,geo.ff,ps] at l11
  have bb := mul_left_cancel₀ (mul_pos (pow_pos z.fp 11) (sq_pos_of_pos pos)).ne' l11
  simp only [realMoment,oddThirteen,Complex.ofReal_re,geo.ff,ps] at l13
  have e := mul_left_cancel₀ (mul_pos (pow_pos z.fp 13) (sq_pos_of_pos pos)).ne' l13
  have aa : p.a = z.a := by simp only [signed13,nr,bb] at e; linarith
  cases p
  cases z
  congr <;> first | exact geo.ff | exact geo.mm | exact geo.qq | exact geo.rr | exact geo.tt

end
end GHUX.Probe
