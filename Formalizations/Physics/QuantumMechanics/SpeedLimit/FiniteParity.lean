/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Quadratic phases on a finite ring have nonnegative parity

`R` is a finite commutative ring and `χ` an additive character of `R`. The functions
`x ↦ χ (a x² + b x)` and the point masses are the finite analogues of Gaussian states (for
`R = ZMod p`, `p` an odd prime: the stabilizer states of one qudit, up to scalars). For the parity
`(P f) x = f (-x)` the expectation `⟨f, P f⟩` is `0` or `|R|` for a quadratic phase and `0` or `1`
for a point mass. In particular it is never negative.

## Main results

* `QSL.FiniteParity.parity_phase`: parity of a quadratic phase: `0` or `|R|`
* `QSL.FiniteParity.parity_point`: parity of a point mass: `0` or `1`

## References

* D. Gross, *Hudson's theorem for finite-dimensional quantum systems*, J. Math. Phys. 47 (2006)
  122107 (nonnegative Wigner function of stabilizer states).
-/

@[expose] public section

open Finset

namespace QSL.FiniteParity

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

/-- The quadratic phase `x ↦ χ (a x² + b x)`. -/
noncomputable def phase (χ : AddChar R ℂ) (a b x : R) : ℂ := χ (a * x ^ 2 + b * x)

/-- The point mass at `k`. -/
def point (k x : R) : ℂ := if x = k then 1 else 0

omit [DecidableEq R] in
lemma star_phase_mul (χ : AddChar R ℂ) (a b x : R) :
    star (phase χ a b x) * phase χ a b (-x) = χ (-(2 * b) * x) := by
  unfold phase
  rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  ring

omit [DecidableEq R] in
/-- **Parity of a quadratic phase**: `0` or `|R|`. -/
theorem parity_phase (χ : AddChar R ℂ) (a b : R) :
    ∑ x, star (phase χ a b x) * phase χ a b (-x) =
      if AddChar.mulShift χ (-(2 * b)) = 0 then (Fintype.card R : ℂ) else 0 := by
  simp only [star_phase_mul]
  exact AddChar.sum_eq_ite (AddChar.mulShift χ (-(2 * b)))

/-- **Parity of a point mass**: `0` or `1`. -/
theorem parity_point (k : R) :
    ∑ x, star (point k x) * point k (-x) =
      if -k = k then 1 else 0 := by
  rw [Finset.sum_eq_single k]
  · simp [point]
  · intro x _ hx
    simp [point, hx]
  · simp

omit [DecidableEq R] in
theorem parity_phase_nonneg (χ : AddChar R ℂ) (a b : R) :
    0 ≤ (∑ x, star (phase χ a b x) * phase χ a b (-x)).re := by
  rw [parity_phase]
  split_ifs <;> simp

theorem parity_point_nonneg (k : R) :
    0 ≤ (∑ x, star (point k x) * point k (-x)).re := by
  rw [parity_point]
  split_ifs <;> simp

end QSL.FiniteParity
