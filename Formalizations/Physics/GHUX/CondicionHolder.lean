/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralParameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hölder pieces of `th:condicion` (GHU X, T7)

From the paper: «For `m` one uses `|√u − √v| ≤ √|u − v|`. The characteristic polynomial is even
in `m`». Closed here, with no pending proofs:

* `sqrt_sub_sqrt_le`: `|√u − √v| ≤ √|u − v|` for `u, v ≥ 0`;
* `abs_sub_le_sqrt_abs_sub_sq`: the form for `m`: `|a − b| ≤ √|a² − b²|` with `a, b ≥ 0`;
* `data_even_m`: the coefficients `Parameters.data k` of the characteristic polynomial do not
  change when `m` is replaced by `-m` (parity in `m`: only `N = m²` enters).

The analytic part of the O(m²) (simple roots at `m = 0`, differentiable dependence) is not here.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Condicion
open GHUX.Spectral
noncomputable section

/-- `|√u − √v| ≤ √|u − v|`, for `u, v ≥ 0`. -/
theorem sqrt_sub_sqrt_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |√u - √v| ≤ √|u - v| := by
  have key : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → v ≤ u → √u - √v ≤ √(u - v) := by
    intro u v hu hv hvu
    have h1 : √u ≤ √v + √(u - v) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      have a := Real.sq_sqrt hv
      have b := Real.sq_sqrt (sub_nonneg.mpr hvu)
      have c : 0 ≤ √v * √(u - v) := by positivity
      nlinarith
    linarith
  rcases le_total v u with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]
    exact key hu hv h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos
      (sub_nonpos.mpr (Real.sqrt_le_sqrt h)), neg_sub, neg_sub]
    exact key hv hu h

/-- Form used for `m`: `|a − b| ≤ √|a² − b²|` if `a, b ≥ 0`
(`sqrt_sub_sqrt_le` is applied to `u = a²`, `v = b²`). -/
theorem abs_sub_le_sqrt_abs_sub_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ √|a ^ 2 - b ^ 2| := by
  have := sqrt_sub_sqrt_le (sq_nonneg a) (sq_nonneg b)
  rwa [Real.sqrt_sq ha, Real.sqrt_sq hb] at this

/-- Parity in `m`: the center of the polynomial depends only on `m²`. -/
theorem center_even (p : Parameters) :
    ({ p with m := -p.m } : Parameters).center = p.center := by
  have hN : ({ p with m := -p.m } : Parameters).N = p.N := by simp [Parameters.N]
  have hP : ({ p with m := -p.m } : Parameters).P = p.P := rfl
  have hD : ({ p with m := -p.m } : Parameters).D = p.D := by
    simp [Parameters.D, hN, hP]; rfl
  have hF : ({ p with m := -p.m } : Parameters).F = p.F := by
    simp [Parameters.F, hN]; rfl
  have hI : ({ p with m := -p.m } : Parameters).I = p.I := rfl
  have e1 : ({ p with m := -p.m } : Parameters).s = p.s := rfl
  have e2 : ({ p with m := -p.m } : Parameters).v = p.v := rfl
  have e3 : ({ p with m := -p.m } : Parameters).h = p.h := rfl
  have e4 : ({ p with m := -p.m } : Parameters).A = p.A := rfl
  have e5 : ({ p with m := -p.m } : Parameters).Q = p.Q := rfl
  have e6 : ({ p with m := -p.m } : Parameters).R = p.R := rfl
  funext k
  rcases k with _|_|_|_|_|_|_|_|_|_|_|_|_|_|k <;>
    simp [Parameters.center, hD, hF, hI, hN, hP, e1, e2, e3, e4, e5, e6]

/-- Parity in `m`: the coefficients of the characteristic polynomial depend only on `m²`. -/
theorem data_even_m (p : Parameters) (k : ℕ) :
    ({ p with m := -p.m } : Parameters).data k = p.data k := by
  simp only [Parameters.data, center_even]
  rfl

end

end GHUX.Condicion
