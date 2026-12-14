/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeSecant

/-!
# Exclusion of collisions for eight moments

Formalizes the elimination of the three breaking variables after projecting the geometric secants
onto the normal. The secant equations and the signs of the table are the input hypotheses.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Solo

theorem projected_unique
    {x y z g d3 d4 d5 D A E C B : ℝ} (hd : 0 < D) (hb : 0 < B)
    (h3 : d3 < 0) (h4 : 0 < d4 - A*d3)
    (h5 : 8*(d5-E*d4+(E*A-C)*d3) + B*(d4-A*d3) < 0)
    (hx : 0 ≤ x) (cone : -|y| ≤ 2*z)
    (e3 : g*d3 + D*x = 0)
    (e4 : g*d4 + D*(A*x + 4*y) = 0)
    (e5 : g*d5 + D*(C*x + 4*E*y - B*z) = 0) :
    g = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  have gp : 0 ≤ g := by
    by_contra! h
    linarith [mul_pos_of_neg_of_neg h h3, mul_nonneg hd.le hx]
  have ey : g*(d4-A*d3) + 4*D*y = 0 := by
    linear_combination e4-A*e3
  have ez : g*(d5-E*d4+(E*A-C)*d3) - B*D*z = 0 := by
    linear_combination e5-E*e4+(E*A-C)*e3
  have hy : y ≤ 0 := by
    by_contra! h
    linarith [mul_nonneg gp h4.le, mul_pos hd h]
  rw [abs_of_nonpos hy, neg_neg] at cone
  have zg : g = 0 := by
    by_contra ng
    have hh := mul_neg_of_pos_of_neg (lt_of_le_of_ne gp (Ne.symm ng)) h5
    have nn := mul_nonneg (mul_nonneg hb.le hd.le) (sub_nonneg.mpr cone)
    linarith only [hh,nn,show g*(8*(d5-E*d4+(E*A-C)*d3) + B*(d4-A*d3)) =
      4*(B*D)*(2*z-y) by linear_combination 8*ez+B*ey]
  subst g
  simp only [zero_mul,zero_add] at e3 ey ez
  exact ⟨rfl,(mul_eq_zero.mp e3).resolve_left hd.ne',
    (mul_eq_zero.mp ey).resolve_left (by positivity),
    (mul_eq_zero.mp (neg_eq_zero.mp (by simpa only [zero_sub, neg_mul] using ez))).resolve_left
      (mul_ne_zero hb.ne' hd.ne')⟩

end GHUX.Solo
