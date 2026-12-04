/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, Claude (AI assistant)
-/
module

public import Formalizations.MeasureTheory.Torricelli
public import Formalizations.MeasureTheory.PappusGuldin

/-!
# Reusable layer: measure theory

Stable names for Torricelli's trumpet (Gabriel's horn) and the Pappus–Guldin volume formula. Each
theorem is proved by the archive theorems it re-exposes (no proof is copied).

## Main results

* `Formalizations.Reusable.torricelli_trumpet`: the solid of revolution of `y = 1/x`, `x ≥ 1`, has
  Lebesgue volume `π`, while its plane section has infinite area (archive:
  `Torricelli.volume_trumpet`, `Torricelli.volume_section_eq_top`).
* `Formalizations.Reusable.pappus_guldin_volume_revolution`: revolving a measurable plane region `R`
  about an axis gives a solid of volume `2π ∫_R r` (archive: `PappusGuldin.volume_revolution`).
-/

@[expose] public section

open MeasureTheory

namespace Formalizations.Reusable

/-- **Torricelli's trumpet** (Gabriel's horn). The solid `{(u, v, t) : t ≥ 1, √(u² + v²) ≤ 1/t}`
in `ℝ³` (the revolution of `y = 1/x`, `x ≥ 1`, about the axis) has Lebesgue volume `π`, while its
plane section `{(x, y) : x ≥ 1, |y| ≤ 1/x}` has infinite area. (The archive also proves that the
surface-area integrand `(1/x) √(1 + 1/x⁴)` (up to the factor `2π`) is not integrable on
`[1, ∞)`; the surface itself is not treated as a measure.)

* Archive: `Torricelli.volume_trumpet` and `Torricelli.volume_section_eq_top`
  (`Formalizations.MeasureTheory.Torricelli`, on the archive's Pappus–Guldin
  `volume_revolution`); no research paper.
* Classical reference: E. Torricelli, *Opera geometrica* (1644); P. Mancosu, *Philosophy of
  Mathematics and Mathematical Practice in the Seventeenth Century*, OUP 1999, ch. 5.
* Example: `torricelli_trumpet.1` is the volume `π`; `torricelli_trumpet.2` the infinite area. -/
theorem torricelli_trumpet :
    volume {q : (ℝ × ℝ) × ℝ | 1 ≤ q.2 ∧ Real.sqrt (q.1.1 ^ 2 + q.1.2 ^ 2) ≤ 1 / q.2}
        = ENNReal.ofReal Real.pi ∧
      volume {p : ℝ × ℝ | 1 ≤ p.1 ∧ |p.2| ≤ 1 / p.1} = ⊤ :=
  ⟨Torricelli.volume_trumpet, Torricelli.volume_section_eq_top⟩

/-- **Pappus–Guldin theorem (volume).** Revolving a measurable plane region `R` (coordinates
`(r, z)`) about the `z`-axis gives the solid `{(u, v, z) : (√(u² + v²), z) ∈ R}` of `ℝ³`, whose
Lebesgue volume is `2π ∫_R r`, i.e. the area of `R` times the length of the circle described by its
centroid. Points of `R` with `r ≤ 0` contribute nothing to either side (`ENNReal.ofReal r = 0`), so
no sign condition on `R` is needed.

* Archive: `PappusGuldin.volume_revolution` (`Formalizations.MeasureTheory.PappusGuldin`, built on
  Mathlib's polar coordinates and Tonelli); the module cites no paper DOI of ours.
* Classical reference: P. Guldin, *Centrobaryca*, Vienna (1635–1641); Pappus of Alexandria,
  *Collection*, Book VII.
* Example: a region contained in the half-plane `r ≤ 0` gives a solid of volume `0` (it meets only
  the axis `u = v = 0`). -/
theorem pappus_guldin_volume_revolution (R : Set (ℝ × ℝ)) (hR : MeasurableSet R) :
    volume {q : (ℝ × ℝ) × ℝ | (Real.sqrt (q.1.1 ^ 2 + q.1.2 ^ 2), q.2) ∈ R}
      = ENNReal.ofReal (2 * Real.pi) * ∫⁻ p in R, ENNReal.ofReal p.1 :=
  PappusGuldin.volume_revolution R hR

end Formalizations.Reusable
