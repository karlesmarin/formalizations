/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.WindowKernel

/-!
# Continuity of the two-window kernel

Justifies the joint continuity of the normalized intensity and of the divided slopes for positive
transfers and compactified couplings.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section

namespace GHUX.Channel

open Set

variable {ι : Type*} [Fintype ι] (c : GHUX.Channel ι)
variable {P : Type*} [TopologicalSpace P] {s t x y : P → ℝ}

private theorem cont_u (hs : Continuous s) (hsp : ∀ a, 0 < s a) :
    Continuous (fun a => c.u (s a)) := by
  unfold u
  apply continuous_finsetSum
  intro i _
  exact continuous_const.div (hs.add continuous_const)
    (fun p => (add_pos_of_pos_of_nonneg (hsp p) (sq_nonneg _)).ne')

private theorem cont_g (hs : Continuous s) (hsp : ∀ a, 0 < s a) :
    Continuous (fun a => c.g (s a)) := by
  unfold g
  apply continuous_finsetSum
  intro i _
  exact (Complex.continuous_ofReal.comp
    (continuous_const.div (hs.add continuous_const)
      (fun p => (add_pos_of_pos_of_nonneg (hsp p) (sq_nonneg _)).ne'))).mul continuous_const

private theorem cont_k (hs : Continuous s) (hsp : ∀ a, 0 < s a) :
    Continuous (fun a => c.k (s a)) :=
  ((c.cont_u hs hsp).pow 2).add
    (((c.cont_g hs hsp).norm.pow 2).div hs (fun a => (hsp a).ne'))

private theorem cont_den (hs : Continuous s) (hsp : ∀ a, 0 < s a) (hx : Continuous x) :
    Continuous (fun a => c.compactDen (s a) (x a)) := by
  have hu := c.cont_u hs hsp
  have hk := c.cont_k hs hsp
  unfold compactDen
  fun_prop

private theorem cont_brightness (hs : Continuous s) (hsp : ∀ a, 0 < s a) :
    Continuous (fun a => ‖c.g (s a)‖ ^ 2 / s a ^ 2) :=
  ((c.cont_g hs hsp).norm.pow 2).div (hs.pow 2) fun a => (pow_pos (hsp a) 2).ne'

theorem continuous_signal (hs : Continuous s) (hsp : ∀ a, 0 < s a)
    (hx : Continuous x) (hxm : ∀ a, x a ∈ Icc 0 1) :
    Continuous (fun a => c.signal (s a) (x a)) :=
  (c.cont_brightness hs hsp).div ((c.cont_den hs hsp hx).pow 2)
    fun a => (pow_pos (c.compactDen_pos (hsp a) (hxm a)) 2).ne'

private theorem cont_cross (hs : Continuous s) (hsp : ∀ a, 0 < s a)
    (ht : Continuous t) (htp : ∀ a, 0 < t a) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun a => c.cross (s a) (t a) (x a) (y a)) := by
  have hus := c.cont_u hs hsp
  have hut := c.cont_u ht htp
  have hks := c.cont_k hs hsp
  have hkt := c.cont_k ht htp
  unfold cross
  fun_prop

/-- Continuity of the divided difference, even on the diagonal and at both endpoints. -/
theorem continuous_slope (hs : Continuous s) (hsp : ∀ a, 0 < s a)
    (ht : Continuous t) (htp : ∀ a, 0 < t a) (hx : Continuous x) (hxm : ∀ a, x a ∈ Icc 0 1)
    (hy : Continuous y) (hym : ∀ a, y a ∈ Icc 0 1) :
    Continuous (fun a => c.slope (s a) (t a) (x a) (y a)) := by
  have dsx := c.cont_den hs hsp hx
  have dsy := c.cont_den hs hsp hy
  have dtx := c.cont_den ht htp hx
  have dty := c.cont_den ht htp hy
  have ba := (c.cont_brightness hs hsp).mul (c.cont_brightness ht htp)
  have hc := c.cont_cross hs hsp ht htp hx hy
  exact ((ba.mul hc).mul ((dsy.mul dtx).add (dsx.mul dty))).div
    ((((dsx.mul dsy).mul dtx).mul dty).pow 2) (fun a =>
      (pow_pos (mul_pos (mul_pos (mul_pos (c.compactDen_pos (hsp a) (hxm a))
        (c.compactDen_pos (hsp a) (hym a))) (c.compactDen_pos (htp a) (hxm a)))
        (c.compactDen_pos (htp a) (hym a))) 2).ne')

end GHUX.Channel
