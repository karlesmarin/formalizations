/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Relative

/-!
# Strict order of the responses of two windows

Factors the difference of products of the kernel for two transfers and controls its sign even on
the diagonal and at the endpoints of the compact interval.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section

namespace GHUX.Channel

open Set

variable {ι : Type*} [Fintype ι] (c : GHUX.Channel ι) {s t x y : ℝ}

/-- The compactified denominator at τ = x. -/
def compactDen (s x : ℝ) : ℝ :=
  (1 - x) ^ 2 + 2 * c.u s * x * (1 - x) + c.k s * x ^ 2

/-- Intensity normalized by the common τ²(1-τ)² factor. -/
def signal (s x : ℝ) : ℝ := (‖c.g s‖ ^ 2 / s ^ 2) / c.compactDen s x ^ 2

/-- Bilinear expression for the divided difference of a two-transfer determinant. -/
def cross (s t x y : ℝ) : ℝ :=
  (1 - x) * ((1 - y) * (2 * (c.u s - c.u t)) + y * (c.k s - c.k t)) +
    x * ((1 - y) * (c.k s - c.k t) + y * (2 * (c.k s * c.u t - c.k t * c.u s)))

/-- Extension through x=y of the divided difference of the intensity determinant. -/
def slope (s t x y : ℝ) : ℝ :=
  (‖c.g s‖ ^ 2 / s ^ 2) * (‖c.g t‖ ^ 2 / t ^ 2) * c.cross s t x y *
    (c.compactDen s y * c.compactDen t x + c.compactDen s x * c.compactDen t y) /
    (c.compactDen s x * c.compactDen s y * c.compactDen t x * c.compactDen t y) ^ 2

theorem compactDen_pos (hs : 0 < s) (hx : x ∈ Icc 0 1) : 0 < c.compactDen s x := by
  have hu := c.u_pos hs
  have hk := c.k_pos hs
  obtain ⟨hl, hr⟩ := hx
  rcases hl.eq_or_lt with h | h
  · simp [compactDen, ← h]
  · have := sub_nonneg.mpr hr
    unfold compactDen
    positivity

theorem signal_nonneg (s x : ℝ) : 0 ≤ c.signal s x :=
  div_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

theorem signal_pos (hs : 0 < s) (hg : c.g s ≠ 0) (hx : x ∈ Icc 0 1) :
    0 < c.signal s x :=
  div_pos (div_pos (pow_pos (norm_pos_iff.mpr hg) 2) (pow_pos hs 2))
    (pow_pos (c.compactDen_pos hs hx) 2)

private theorem mixture_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Icc 0 1) :
    0 < (1 - x) * a + x * b := by
  rcases hx.1.eq_or_lt with h | h
  · simpa [← h] using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hx.2) ha.le) (mul_pos h hb)

theorem cross_pos (hs : 0 < s) (hst : s < t) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    0 < c.cross s t x y := by
  have hu := sub_pos.mpr (c.u_strictAnti hs hst)
  have hk := sub_pos.mpr (c.k_strictAnti hs hst)
  have hc := sub_pos.mpr (c.k_cross hs hst)
  exact mixture_pos (mixture_pos (mul_pos zero_lt_two hu) hk hy)
    (mixture_pos hk (mul_pos zero_lt_two hc) hy) hx

theorem cross_eq (s t x y : ℝ) :
    c.compactDen s y * c.compactDen t x - c.compactDen s x * c.compactDen t y =
      (y - x) * c.cross s t x y := by
  unfold compactDen cross
  ring

private theorem fractions (a b d e f g w q : ℝ) (hd : 0 < d) (he : 0 < e)
    (hf : 0 < f) (hg : 0 < g) (h : e * f - d * g = q * w) :
    a / d ^ 2 * (b / g ^ 2) - a / e ^ 2 * (b / f ^ 2) =
      q * (a * b * w * (e * f + d * g) / (d * e * f * g) ^ 2) := by
  field_simp
  linear_combination a * b * (e * f + d * g) * h

theorem signal_det (hs : 0 < s) (ht : 0 < t) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    c.signal s x * c.signal t y - c.signal s y * c.signal t x =
      (y - x) * c.slope s t x y :=
  fractions _ _ _ _ _ _ _ _ (c.compactDen_pos hs hx) (c.compactDen_pos hs hy)
    (c.compactDen_pos ht hx) (c.compactDen_pos ht hy) (c.cross_eq s t x y)

theorem slope_swap (s t x y : ℝ) : c.slope t s x y = -c.slope s t x y := by
  have e : c.cross t s x y = -c.cross s t x y := by unfold cross; ring
  unfold slope
  rw [e]
  ring

theorem slope_pos (hs : 0 < s) (hst : s < t) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (hgs : c.g s ≠ 0) (hgt : c.g t ≠ 0) : 0 < c.slope s t x y := by
  have ht := hs.trans hst
  have h₁ := c.compactDen_pos hs hx
  have h₂ := c.compactDen_pos hs hy
  have h₃ := c.compactDen_pos ht hx
  have h₄ := c.compactDen_pos ht hy
  have ha := norm_pos_iff.mpr hgs
  have hb := norm_pos_iff.mpr hgt
  have h := c.cross_pos hs hst hx hy
  unfold slope
  positivity

theorem slope_nonneg (hs : 0 < s) (hst : s < t) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    0 ≤ c.slope s t x y := by
  by_cases hgs : c.g s = 0
  · simp [slope, hgs]
  by_cases hgt : c.g t = 0
  · simp [slope, hgt]
  exact (c.slope_pos hs hst hx hy hgs hgt).le

/-- Removal of the common vanishing factor matches the actual matrix intensity. -/
theorem compact_signal [DecidableEq ι] (hs : 0 < s) (hy : 0 < y) :
    ‖c.matrixAmp s y‖ ^ 2 =
      (y / (1 + y) ^ 2) ^ 2 * c.signal s (y / (1 + y)) := by
  have h : c.compactDen s (y / (1 + y)) = c.den s y / (1 + y) ^ 2 := by
    unfold compactDen den
    field_simp
    ring
  have hd := c.den_pos hs hy.le
  rw [(c.matrix_entries hs hy.le).2, c.amp_norm hs hy.le, signal, h]
  field_simp

end GHUX.Channel
