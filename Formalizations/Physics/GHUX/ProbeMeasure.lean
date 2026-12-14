/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.ProbeEvenPhysical

/-!
# Physical observables and reduced coordinates of the probe

Identifies the data of the inversion formulas with the physical powers. When normalized by the
portal, an insertion coefficient remains that is uniformly positive on the box.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Probe

noncomputable section
open Matrix RingMatrix Point

def realMoment (p : Point) (j : ℕ) :=
  ((physicalMatrix p ^ j) (Sum.inl 0) (Sum.inl 0)).re

def measuredCross (p : Point) :=
  ‖(physicalMatrix p ^ 2) (Sum.inl 0) (Sum.inl 1)‖

theorem measureFirst (p : Point) : realMoment p 2 = p.mass := by
  rw [realMoment,massSquare,Complex.ofReal_re]

theorem measureScale (p : Point) :
    16*measuredCross p^2 / realMoment p 2 = p.H := by
  rw [measureFirst,measuredCross,probeRead]
  exact scaleRead_eq p

theorem measureGeom (p : Point) :
    realMoment p 4 / realMoment p 2 = p.g ∧
    realMoment p 6 / realMoment p 2 = p.geom3 ∧
    realMoment p 8 / realMoment p 2 = p.geom4 := by
  have pos := (massPos p).ne'
  simp [realMoment,massSquare,fourthMoment,sixthMoment,eighthMoment,
    mul_div_cancel_left₀ _ pos]

theorem portalFactor (p : Point) (j : ℕ) :
    p.mass * p.f^j * p.ell^2 = p.f^(j+2)* (pathScale p)^2 := by
  unfold Point.mass H ell pathScale
  rw [pow_add]
  ring

theorem uniformEll (p : Point) : (4/125 : ℝ) ≤ p.ell := by
  have ht := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2/5) p.tp.le).mpr p.ht.1
  have h := mul_le_mul p.hq.1 ht (by norm_num : (0 : ℝ) ≤ (2/5)^2) p.qp.le
  unfold ell
  linarith

theorem normalizedEven (p : Point) :
    ((realMoment p 14-realMoment (withoutInsertions p) 14)/p.mass)/(p.f^12*p.ell^2) = p.F7 ∧
    ((realMoment p 16-realMoment (withoutInsertions p) 16)/p.mass)/(p.f^14*p.ell^2) = p.F8 := by
  have h (j : ℕ) : 0 < p.mass*(p.f^j*p.ell^2) :=
    mul_pos (massPos p) (mul_pos (pow_pos p.fp j)
      (sq_pos_of_pos (lt_of_lt_of_le (by norm_num) (uniformEll p))))
  have e14 := congrArg Complex.re (evenFourteen p)
  have e16 := congrArg Complex.re (evenSixteen p)
  change realMoment p 14-realMoment (withoutInsertions p) 14 = _ at e14
  change realMoment p 16-realMoment (withoutInsertions p) 16 = _ at e16
  rw [Complex.ofReal_re, ← portalFactor p 12] at e14
  rw [Complex.ofReal_re, ← portalFactor p 14] at e16
  rw [e14,e16,div_div,div_div]
  have h12 : p.mass*p.f^12*p.ell^2 ≠ 0 := by simpa only [mul_assoc] using (h 12).ne'
  have h14 : p.mass*p.f^14*p.ell^2 ≠ 0 := by simpa only [mul_assoc] using (h 14).ne'
  constructor
  · simpa only [mul_assoc] using mul_div_cancel_left₀ p.F7 h12
  · simpa only [mul_assoc] using mul_div_cancel_left₀ p.F8 h14

end
end GHUX.Probe
