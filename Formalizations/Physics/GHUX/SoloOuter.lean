/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SoloElimination

/-!
# Bound for recovering the insertions from their exterior product

The square of the Frobenius norm is expressed by entries of the rank-one matrix. The exponent one
half and the bound with positive threshold of the sum of the insertions are verified.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Solo

noncomputable section

def frobSq (a b c d : ℝ) :=
  (a^2-c^2)^2 + 2*(a*b-c*d)^2 + (b^2-d^2)^2

def diffSq (a b c d : ℝ) := (a-c)^2+(b-d)^2

theorem frob_estimate (a b c d : ℝ) :
    diffSq a b c d * ((a+c)^2+(b+d)^2) ≤ 2*frobSq a b c d := by
  unfold diffSq frobSq
  nlinarith [sq_nonneg ((a^2+b^2)-(c^2+d^2))]

theorem half_exponent {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (diffSq a b c d)^2 ≤ 2*frobSq a b c d := by
  have h : diffSq a b c d ≤ (a+c)^2+(b+d)^2 := by
    unfold diffSq
    nlinarith [mul_nonneg ha hc,mul_nonneg hb hd]
  have pos : 0 ≤ diffSq a b c d := by unfold diffSq; positivity
  rw [pow_two]
  exact (mul_le_mul_of_nonneg_left h pos).trans (frob_estimate a b c d)

theorem threshold {a b c d e : ℝ} (he : 0 ≤ e)
    (h1 : e ≤ a+b) (h2 : e ≤ c+d) :
    e^2 * diffSq a b c d ≤ frobSq a b c d := by
  have h : 0 ≤ a+b+c+d := by linarith
  have hh : (2*e)^2 ≤ (a+b+c+d)^2 := by
    apply (sq_le_sq₀ (by positivity) h).mpr
    linarith
  have step : 2*e^2 ≤ (a+c)^2+(b+d)^2 := by
    nlinarith [sq_nonneg (a+c-(b+d))]
  have pos : 0 ≤ diffSq a b c d := by unfold diffSq; positivity
  have e1 := mul_le_mul_of_nonneg_left step pos
  linarith only [e1,frob_estimate a b c d]

end
end GHUX.Solo
