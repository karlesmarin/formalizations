/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Channel

/-!
# Inversion of the filter at one and two transfers

Proves the monotonicity, the arc equation and the ambiguity of a single modulus. Recovers the
coupling with two nonzero signals using the scalar formulas.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section

namespace GHUX.Channel

open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] (c : GHUX.Channel ι) {s t x y z : ℝ}

/-- The response increases strictly on the full closed half-line. -/
theorem response_strictMono (hs : 0 < s) : StrictMonoOn (c.response s) (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hu := c.u_pos hs
  have hk := c.k_pos hs
  unfold response
  rw [sub_lt_sub_iff_left, div_lt_div_iff₀ (c.den_pos hs hy) (c.den_pos hs hx)]
  have hp : 0 < (y - x) *
      (c.u s + c.k s * (x + y) + c.k s * c.u s * x * y) :=
    mul_pos (sub_pos.mpr hxy) (by positivity)
  unfold den
  linarith only [hp]

/-- Endpoints and a quantitative tail bound for the approach to 1. -/
theorem response_bounds (hs : 0 < s) (hy : 0 ≤ y) :
    c.response s 0 = 0 ∧ 0 < 1 - c.response s y ∧
      1 - c.response s y ≤ 1 / (1 + y * c.u s) := by
  have hu := c.u_pos hs
  refine ⟨by simp [response, den], ?_⟩
  rw [response, sub_sub_cancel]
  have hd := c.den_pos hs hy
  refine ⟨div_pos (by positivity) hd, ?_⟩
  rw [div_le_div_iff₀ hd (by positivity), one_mul, ← pow_two, c.den_eq]
  exact le_add_of_nonneg_right (by positivity)

/-- The exchange is defined for positive couplings and preserves the complex phase. -/
theorem amp_dual (hs : 0 < s) (hy : 0 < y) : c.amp s (c.dual s y) = c.amp s y := by
  have hk := c.k_pos hs
  have hdy := c.dual_pos hs hy
  have h : c.dual s y / (s * c.den s (c.dual s y)) = y / (s * c.den s y) := by
    rw [div_eq_div_iff (mul_pos hs (c.den_pos hs hdy.le)).ne'
      (mul_pos hs (c.den_pos hs hy.le)).ne']
    unfold den dual
    field_simp
    ring
  have h' := congrArg Complex.ofReal h
  simp only [Complex.ofReal_div] at h'
  unfold amp
  rw [neg_mul, neg_div, neg_mul, neg_div, mul_div_right_comm,
    mul_div_right_comm (y : ℂ), h']

theorem response_dual (hs : 0 < s) (hy : 0 < y) :
    c.response s (c.dual s y) = 1 - c.response s y := by
  have hk := c.k_pos hs
  have hdy := c.dual_pos hs hy
  have hd := c.den_pos hs hy.le
  have hd' := c.den_pos hs hdy.le
  unfold response
  field_simp
  unfold den dual
  field_simp
  ring

/-- All positive preimages of a nonzero channel modulus at one transfer. -/
theorem amp_norm_eq_iff (hs : 0 < s) (hg : c.g s ≠ 0) (hy : 0 < y) (hz : 0 < z) :
    ‖c.amp s z‖ = ‖c.amp s y‖ ↔ z = y ∨ z = c.dual s y := by
  constructor
  · intro h
    rw [c.amp_norm hs hz.le, c.amp_norm hs hy.le,
      div_eq_div_iff (mul_pos hs (c.den_pos hs hz.le)).ne'
        (mul_pos hs (c.den_pos hs hy.le)).ne'] at h
    unfold den at h
    have e : s * ‖c.g s‖ * ((z - y) * (1 - z * (c.k s * y))) = 0 := by
      linarith only [h]
    have hn := (mul_pos hs (norm_pos_iff.mpr hg)).ne'
    rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hn) with e | e
    · exact Or.inl (sub_eq_zero.mp e)
    · exact Or.inr ((eq_div_iff (mul_pos (c.k_pos hs) hy).ne').mpr (sub_eq_zero.mp e).symm)
  · rintro (rfl | rfl)
    · rfl
    · rw [c.amp_dual hs hy]

/-- The two positive preimages coincide precisely at half response. -/
theorem dual_fixed_iff_half (hs : 0 < s) (hy : 0 < y) :
    c.dual s y = y ↔ c.response s y = 1 / 2 := by
  have e := c.response_dual hs hy
  constructor
  · intro h
    rw [h] at e
    linarith only [e]
  · intro h
    apply (c.response_strictMono hs).injOn (c.dual_pos hs hy).le hy.le
    linarith only [e, h]

/-- Unique fixed coupling, expressed with κ rather than its square. -/
theorem dual_fixed_iff (hs : 0 < s) (hy : 0 < y) :
    c.dual s y = y ↔ y = 1 / √(c.k s) := by
  have hk := c.k_pos hs
  have hr := Real.sqrt_pos.mpr hk
  unfold dual
  rw [div_eq_iff (mul_pos hk hy).ne', eq_div_iff hr.ne']
  have he : (y * √(c.k s)) ^ 2 = y * (c.k s * y) := by
    rw [mul_pow, Real.sq_sqrt hk.le]
    ring
  constructor
  · intro h
    have hp := mul_pos hy hr
    nlinarith only [he, h, hp, sq_nonneg (y * √(c.k s) - 1)]
  · intro h
    rw [← he, h, one_pow]

/-- The peak modulus occurs at the fixed point, with strict inequality elsewhere. -/
theorem amp_peak (hs : 0 < s) (hg : c.g s ≠ 0) (hy : 0 ≤ y)
    (hne : y ≠ 1 / √(c.k s)) : ‖c.amp s y‖ < ‖c.amp s (1 / √(c.k s))‖ := by
  have hk := c.k_pos hs
  have hr := Real.sqrt_pos.mpr hk
  have hp := one_div_pos.mpr hr
  rw [c.amp_norm hs hy, c.amp_norm hs hp.le,
    div_lt_div_iff₀ (mul_pos hs (c.den_pos hs hy)) (mul_pos hs (c.den_pos hs hp.le))]
  have e : c.k s * (1 / √(c.k s)) ^ 2 = 1 := by
    rw [div_pow, Real.sq_sqrt hk.le, one_pow, mul_div_cancel₀ _ hk.ne']
  have h : 0 < s * ‖c.g s‖ * (1 / √(c.k s)) * c.k s * (y - 1 / √(c.k s)) ^ 2 :=
    mul_pos (mul_pos (mul_pos (mul_pos hs (norm_pos_iff.mpr hg)) hp) hk)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have h' := congrArg (fun r : ℝ => s * ‖c.g s‖ * (1 / √(c.k s) - y) * r) e
  unfold den
  linarith only [h, h']

/-- The measured point lies on the active circle of the single-channel model. -/
theorem circle (hs : 0 < s) (hg : c.g s ≠ 0) (hy : 0 ≤ y) :
    let a := √s * ‖c.amp s y‖
    c.response s y * (1 - c.response s y) = a * (a + √s * c.u s / ‖c.g s‖) := by
  intro a
  have hd := c.den_pos hs hy
  have hn := norm_pos_iff.mpr hg
  have ha : a ^ 2 = y ^ 2 * (‖c.g s‖ ^ 2 / s) / (c.den s y) ^ 2 := by
    unfold a
    rw [mul_pow, Real.sq_sqrt hs.le, c.amp_norm hs hy]
    field_simp
  have hb : a * (√s * c.u s / ‖c.g s‖) = y * c.u s / c.den s y := by
    unfold a
    rw [c.amp_norm hs hy]
    field_simp
    rw [Real.sq_sqrt hs.le]
    ring
  rw [mul_add a, ← pow_two, ha, hb]
  unfold response
  field_simp
  rw [c.den_eq]
  field_simp
  ring

/-- The exceptional channel is identically silent. -/
theorem amp_zero (hg : c.g s = 0) (y : ℝ) : c.amp s y = 0 := by
  simp [amp, hg]

/-- The measured combination P_s, with R an absolute amplitude modulus. -/
def readout (s R : ℝ) : ℝ := ‖c.g s‖ / (s * R) - 2 * c.u s

/-- Reconstruction from two absolute moduli. -/
def recover (s t R T : ℝ) : ℝ := (c.readout s R - c.readout t T) / (c.k s - c.k t)

theorem readout_amp (hs : 0 < s) (hg : c.g s ≠ 0) (hy : 0 < y) :
    c.readout s ‖c.amp s y‖ = 1 / y + c.k s * y := by
  have hd := c.den_pos hs hy.le
  have hn := norm_pos_iff.mpr hg
  rw [readout, c.amp_norm hs hy.le]
  field_simp
  unfold den
  ring

/-- No ordering of the two measurements is required. Distinct transfers suffice. -/
theorem recover_amp (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t)
    (hgs : c.g s ≠ 0) (hgt : c.g t ≠ 0) (hy : 0 < y) :
    c.recover s t ‖c.amp s y‖ ‖c.amp t y‖ = y := by
  have hk : c.k s ≠ c.k t := by
    rcases lt_or_gt_of_ne hst with h | h
    · exact (c.k_strictAnti hs h).ne'
    · exact (c.k_strictAnti ht h).ne
  rw [recover, c.readout_amp hs hgs hy, c.readout_amp ht hgt hy,
    div_eq_iff (sub_ne_zero.mpr hk)]
  ring

end GHUX.Channel
