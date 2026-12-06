/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, Claude (AI assistant)
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Reduction identities behind the z₂M computations

Four polynomial identities of the kind used to reduce the number of squares in a biquadratic
display, as context for the second-order Zarankiewicz problem (the weighted paper cited above and
its predecessor, doi:10.5281/zenodo.24853141, work in this setting; neither paper states these
identities literally). The monomials are `x_i y_j`. Under `2 f² = 1`, `v² = 4 f - 2` the motif `M75`
(nine forms on the 4 × 4 grid) equals an explicit sum of eight squares; under `r2² = 2`, `r3² = 3`
the motif `M86` does too. A weighted star on a 2 × 2 rectangle needs only two squares instead of
three when `(α β)² = 1`, and three squares `(b + a/2)²`, `(c + a/2)²`, `(d + 3a/8)²` equal two
squares, since `a d = b c`. Each proof is a single `linear_combination` or `ring`, with the
cofactors computed and checked exactly beforehand. The theorems say nothing about minimality (that
seven squares do not suffice) nor about reducibility for all weights.

## Main results

* `Z2MIdentities.M75_eight_squares`: the motif `M75` equals an eight-square expression when `2 f² = 1` and `v² = 4 f - 2`
* `Z2MIdentities.M86_eight_squares`: the motif `M86` equals an eight-square expression when `r2² = 2` and `r3² = 3`
* `Z2MIdentities.weighted_star_two_by_two`: `a² + (d + α b)² + (d + β c)² = (a - α β d)² + (α b + β c + d)²` when `(α β)² = 1`, with `a = x0 y0`, `b = x0 y1`, `c = x1 y0`, `d = x1 y1`
* `Z2MIdentities.weights_three_to_two`: `(b + a/2)² + (c + a/2)² + (d + 3a/8)² = (b + c + a/2)² + (d - 5a/8)²` for the same `a, b, c, d`

## References

* C. Marín, *Weighted displays in the 5×4 second-order Zarankiewicz problem*, Zenodo (2026), doi:10.5281/zenodo.24889243 (context: the paper does not state these identities literally).
-/

@[expose] public section

namespace Z2MIdentities

/-- The 9-form motif `M75` on the 4 x 4 grid, as a polynomial in the monomials `x_i y_j`, equals a sum of eight squares once `2 f^2 = 1` and `v^2 = 4 f - 2`: the eight-square side is written with `f` and `v`. -/
theorem M75_eight_squares (f v x0 x1 x2 x3 y0 y1 y2 y3 : ℝ) (hf : 2*f^2 = 1) (hv : v^2 = 4*f - 2) :
    x0^2*y0^2 + x0^2*y1^2 + x0^2*y2^2 + x0^2*y3^2 + 2*x0*x3*y0*y3 + x1^2*y0^2 + x1^2*y2^2 + x1^2*y3^2 + 2*x1*x2*y0*y2 + x2^2*y0^2 + x2^2*y1^2 + x2^2*y2^2 + 2*x2*x3*y2*y3 + x3^2*y0^2 + x3^2*y3^2 = 2*f^2*x0^2*y0^2 + 2*f^2*x1^2*y0^2 + 2*f^2*x2^2*y0^2 + 2*f^2*x3^2*y0^2 - 4*f*x0^2*y0^2 - 4*f*x2^2*y0^2 + v^2*x0^2*y0^2 + v^2*x2^2*y0^2 + 2*x0^2*y0^2 + x0^2*y1^2 + x0^2*y2^2 + x0^2*y3^2 + 2*x0*x3*y0*y3 + x1^2*y2^2 + x1^2*y3^2 + 2*x1*x2*y0*y2 + 2*x2^2*y0^2 + x2^2*y1^2 + x2^2*y2^2 + 2*x2*x3*y2*y3 + x3^2*y3^2 := by
  linear_combination (-y0^2*(x0^2 + x1^2 + x2^2 + x3^2)) * hf + (-y0^2*(x0^2 + x2^2)) * hv

/-- The 9-form motif `M86` on the 4 x 4 grid equals a sum of eight squares once `r2^2 = 2` and `r3^2 = 3`: the eight-square side is written with `r2` and `r3`. -/
theorem M86_eight_squares (r2 r3 x0 x1 x2 x3 y0 y1 y2 y3 : ℝ) (h2 : r2^2 = 2) (h3 : r3^2 = 3) :
    x0^2*y0^2 + x0^2*y1^2 + x0^2*y2^2 + 2*x0*x1*y2*y3 + x1^2*y0^2 + x1^2*y2^2 + 2*x1^2*y3^2 + 2*x1*x3*y1*y3 + x2^2*y1^2 + x2^2*y2^2 + x3^2*y0^2 + 2*x3^2*y0*y2 + x3^2*y1^2 + x3^2*y2^2 = r2^2*x0^2*y0^2/2 + r2^2*x0^2*y2^2/2 + r2^2*x0*x1*y2*y3 + r2^2*x0*x3*y0*y1/2 + r2^2*x0*x3*y1*y2/2 + r2^2*x1^2*y3^2 + r2^2*x1*x3*y1*y3 + r2^2*x3^2*y1^2/2 + r3^2*x3^2*y0^2/4 + r3^2*x3^2*y0*y2/2 + r3^2*x3^2*y2^2/4 + x0^2*y1^2 - x0*x3*y0*y1 - x0*x3*y1*y2 + x1^2*y0^2 + x1^2*y2^2 + x2^2*y1^2 + x2^2*y2^2 + x3^2*y0^2/4 + x3^2*y0*y2/2 + x3^2*y2^2/4 := by
  linear_combination (-(x0^2*y0^2 + x0^2*y2^2 + 2*x0*x1*y2*y3 + x0*x3*y0*y1 + x0*x3*y1*y2 + 2*x1^2*y3^2 + 2*x1*x3*y1*y3 + x3^2*y1^2)/2) * h2 + (-x3^2*(y0 + y2)^2/4) * h3

/-- Weighted star on a `2 x 2` rectangle, with `a = x0 y0`, `b = x0 y1`, `c = x1 y0`, `d = x1 y1`:
if `(alpha beta)^2 = 1` then `a^2 + (d + alpha b)^2 + (d + beta c)^2 = (a - alpha beta d)^2 + (alpha b + beta c + d)^2`,
so three squares collapse to two. -/
theorem weighted_star_two_by_two (al be x0 x1 y0 y1 : ℝ) (hs : al^2*be^2 = 1) :
    (x0*y0)^2 + (x1*y1 + al*(x0*y1))^2 + (x1*y1 + be*(x1*y0))^2 =
      (x0*y0 - al*be*(x1*y1))^2 + (al*(x0*y1) + be*(x1*y0) + x1*y1)^2 := by
  linear_combination (-(x1*y1)^2) * hs

/-- With weights, three squares equal two (no hypothesis): for `a = x0 y0`, `b = x0 y1`, `c = x1 y0`, `d = x1 y1`
we have `(b + a/2)^2 + (c + a/2)^2 + (d + 3a/8)^2 = (b + c + a/2)^2 + (d - 5a/8)^2`, because `a d = b c`. -/
theorem weights_three_to_two (x0 x1 y0 y1 : ℝ) :
    (x0*y1 + x0*y0/2)^2 + (x1*y0 + x0*y0/2)^2 + (x1*y1 + 3*(x0*y0)/8)^2 =
      (x0*y1 + x1*y0 + x0*y0/2)^2 + (x1*y1 - 5*(x0*y0)/8)^2 := by
  ring

end Z2MIdentities
