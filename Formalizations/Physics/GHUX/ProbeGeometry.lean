/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbePoint

/-!
# Secant of the geometry with the crossed reading

The variation of the angle is bounded by the variations of U, V and q. The estimate compares two
points of the box directly.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
namespace Point
variable (p z : Point)

def aux := p.U*(8+p.U)-p.V

theorem aux_eq : p.aux = 4*p.angle^3 + p.U*(p.angle-2)^2 - (p.r*p.angle)^2 := by
  unfold aux V U
  ring

theorem prodCap : 0 ≤ p.r*p.angle ∧ p.r*p.angle ≤ 2 := by
  have ha := p.angleBox
  have h := mul_le_mul p.hr.2 ha.2 (by linarith [ha.1]) (by norm_num)
  exact ⟨mul_nonneg p.rp.le (by linarith [ha.1]),by linarith⟩

theorem rStep (ha : p.angle ≤ z.angle) :
    z.r - p.r ≤ (8/5)*(z.angle-p.angle) + 5*|z.q-p.q| := by
  have e : z.r-p.r = 4*z.q*(z.angle-p.angle) + 4*(z.q-p.q)*(p.angle-2) := by
    linear_combination p.rAngle - z.rAngle
  rw [e]
  have h₁ := mul_le_mul_of_nonneg_right z.hq.2 (sub_nonneg.mpr ha)
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self (z.q-p.q)) (sub_nonneg.mpr p.angleBox.1)
  have h₃ := mul_le_mul_of_nonneg_left p.angleBox.2 (abs_nonneg (z.q-p.q))
  linarith

theorem prodStep (ha : p.angle ≤ z.angle) :
    (z.r*z.angle)^2 - (p.r*p.angle)^2 ≤ 24*(z.angle-p.angle) + 68*|z.q-p.q| := by
  have h₀ : 0 ≤ p.angle := by linarith [p.angleBox.1]
  have h₁ := mul_le_mul_of_nonneg_right z.hr.2 (sub_nonneg.mpr ha)
  have h₂ := mul_le_mul_of_nonneg_right (rStep p z ha) h₀
  have h₃ := mul_le_mul_of_nonneg_right p.angleBox.2 (sub_nonneg.mpr ha)
  have h₄ := mul_le_mul_of_nonneg_right p.angleBox.2 (abs_nonneg (z.q-p.q))
  have b : z.r*z.angle-p.r*p.angle ≤ 6*(z.angle-p.angle)+17*|z.q-p.q| := by
    linarith [abs_nonneg (z.q-p.q)]
  obtain ⟨pp,pu⟩ := p.prodCap
  obtain ⟨zp,zu⟩ := z.prodCap
  have h := mul_le_mul b (show z.r*z.angle+p.r*p.angle ≤ 4 by linarith)
    (add_nonneg zp pp) (by linarith [abs_nonneg (z.q-p.q)])
  linarith

theorem uStep (ha : p.angle ≤ z.angle) :
    -2*|z.U-p.U| ≤ z.U*(z.angle-2)^2 - p.U*(p.angle-2)^2 := by
  have hp := sub_nonneg.mpr p.angleBox.1
  have hz : (p.angle-2)^2 ≤ (z.angle-2)^2 := by gcongr
  have hu : 0 ≤ z.U := by unfold U; positivity
  have lower := mul_le_mul_of_nonneg_left hz hu
  have cap : (p.angle-2)^2 ≤ (5/4 : ℝ)^2 := by
    gcongr
    linarith [p.angleBox.2]
  have k := mul_le_mul_of_nonneg_right (neg_le_abs (z.U-p.U)) (sq_nonneg (p.angle-2))
  have j := mul_le_mul_of_nonneg_left cap (abs_nonneg (z.U-p.U))
  linarith [abs_nonneg (z.U-p.U)]

theorem orderedAngle (ha : p.angle ≤ z.angle) :
    diff angle z p ≤ diff aux z p + 2*diff U z p + 68*diff q z p := by
  have aa := p.angleBox.1
  have ab := z.angleBox.1
  have h₁ : 12 ≤ z.angle^2 + p.angle*z.angle + p.angle^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr aa) (sub_nonneg.mpr ab)]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr ha)
  have h₃ := p.uStep z ha
  have h₄ := p.prodStep z ha
  unfold diff
  rw [abs_of_nonneg (sub_nonneg.mpr ha)]
  have h₅ := le_abs_self (z.aux-p.aux)
  have e : z.aux-p.aux = 4*(z.angle^3-p.angle^3) +
      (z.U*(z.angle-2)^2-p.U*(p.angle-2)^2) - ((z.r*z.angle)^2-(p.r*p.angle)^2) := by
    rw [z.aux_eq,p.aux_eq]
    ring
  have k : 12*(z.angle-p.angle) ≤ z.angle^3-p.angle^3 := by
    convert h₂ using 1
    ring
  linarith [abs_nonneg (z.q-p.q)]

theorem angleControl : diff angle z p ≤ diff aux z p + 2*diff U z p + 68*diff q z p := by
  rcases le_total p.angle z.angle with h|h
  · exact p.orderedAngle z h
  · have sym (f : Point → ℝ) : diff f z p = diff f p z := abs_sub_comm _ _
    simp only [sym]
    exact z.orderedAngle p h

end Point
end
end GHUX.Probe
