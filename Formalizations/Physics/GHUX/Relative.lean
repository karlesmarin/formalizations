/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Resolvent

/-!
# Inversion without absolute scale

Reduces the relative reading of two ordered positive transfers to a quadratic equation and proves
that it has a unique positive solution if both signals are nonzero.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section

namespace GHUX.Channel

variable {ι : Type*} [Fintype ι] (c : GHUX.Channel ι) {s t x y : ℝ}

/-- The pointwise ratio is strictly increasing without a differentiability argument. -/
theorem ratio_strictMono (hs : 0 < s) (hst : s < t) :
    StrictMonoOn (fun y => c.den s y / c.den t y) (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have ht := hs.trans hst
  rw [div_lt_div_iff₀ (c.den_pos ht hx) (c.den_pos ht hy)]
  have hu := sub_pos.mpr (c.u_strictAnti hs hst)
  have hk := sub_pos.mpr (c.k_strictAnti hs hst)
  have hc := sub_pos.mpr (c.k_cross hs hst)
  have hp : 0 < (y - x) *
      (2 * (c.u s - c.u t) + (x + y) * (c.k s - c.k t) +
        2 * x * y * (c.k s * c.u t - c.k t * c.u s)) :=
    mul_pos (sub_pos.mpr hxy) (by positivity)
  unfold den
  linarith only [hp]

theorem ratio_bounds (hs : 0 < s) (hst : s < t) (hy : 0 < y) :
    1 < c.den s y / c.den t y ∧ c.den s y / c.den t y < c.k s / c.k t := by
  have ht := hs.trans hst
  constructor
  · have h := c.ratio_strictMono hs hst (Set.mem_Ici.mpr le_rfl) hy.le hy
    simpa [den] using h
  · rw [div_lt_div_iff₀ (c.den_pos ht hy.le) (c.k_pos ht)]
    have hk := c.k_strictAnti hs hst
    have hc := mul_lt_mul_of_pos_right (c.k_cross hs hst) hy
    unfold den
    linarith only [hk, hc]

variable [DecidableEq ι]

/-- Observable obtained from two moduli with the same unknown gain. -/
def ratio (s t y : ℝ) : ℝ :=
  t * ‖c.g s * c.matrixAmp t y‖ / (s * ‖c.g t * c.matrixAmp s y‖)

theorem ratio_eq (hs : 0 < s) (hst : s < t) (hgs : c.g s ≠ 0) (hgt : c.g t ≠ 0)
    (hy : 0 < y) : c.ratio s t y = c.den s y / c.den t y := by
  have ht := hs.trans hst
  have hns := norm_pos_iff.mpr hgs
  have hnt := norm_pos_iff.mpr hgt
  have hds := c.den_pos hs hy.le
  have hdt := c.den_pos ht hy.le
  rw [ratio, (c.matrix_entries ht hy.le).2, (c.matrix_entries hs hy.le).2,
    Complex.norm_mul, Complex.norm_mul, c.amp_norm hs hy.le, c.amp_norm ht hy.le]
  field_simp

/-- The measured ratio lies strictly between its endpoint values and the
quadratic equation in a candidate coupling z has exactly one positive root. -/
theorem relative_recovery (hs : 0 < s) (hst : s < t) (hgs : c.g s ≠ 0)
    (hgt : c.g t ≠ 0) (hy : 0 < y) :
    let r := c.ratio s t y
    1 < r ∧ r < c.k s / c.k t ∧
      ∀ z : ℝ, 0 < z →
        ((c.k s - r * c.k t) * z ^ 2 + 2 * (c.u s - r * c.u t) * z + 1 - r = 0 ↔
          z = y) := by
  intro r
  have hr : r = c.den s y / c.den t y := c.ratio_eq hs hst hgs hgt hy
  have hbounds := c.ratio_bounds hs hst hy
  refine ⟨hr.symm ▸ hbounds.1, hr.symm ▸ hbounds.2, ?_⟩
  intro z hz
  have e : (c.k s - r * c.k t) * z ^ 2 + 2 * (c.u s - r * c.u t) * z + 1 - r =
      c.den s z - r * c.den t z := by
    unfold den
    ring
  rw [e, sub_eq_zero, ← div_eq_iff (c.den_pos (hs.trans hst) hz.le).ne', hr]
  exact ⟨fun h => (c.ratio_strictMono hs hst).injOn hz.le hy.le h, fun h => by rw [h]⟩

end GHUX.Channel
