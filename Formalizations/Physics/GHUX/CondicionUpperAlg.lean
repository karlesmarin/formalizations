/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralParameters
public import Mathlib.Tactic

/-!
# Algebraic steps of the upper bound of `th:condicion` (GHU X, T7, H1)

* `quotient_lipschitz`: «If `|u/v| ≤ C`, the variation of the quotient between two points is
  bounded by `(|Δu| + C|Δv|)/min(|v₁|,|v₂|)`»;
* `center_odd`: factorization of the even part before normalizing: «each monomial of that part
  carries at least one insertion». The coefficients `center k` with `k` odd are
  `a · U_k + b · W_k` with `U_k, W_k = oddCoef p k` polynomials in `(t, q, r, m²)` only
  (`oddCoef_ab`: they do not depend on `α, β`).

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Condicion
open GHUX.Spectral
noncomputable section

/-- Quotient: `|u₁/v₁ - u₂/v₂| ≤ (|u₁ - u₂| + C |v₁ - v₂|) / |v₁|` if `|u₂/v₂| ≤ C`. -/
theorem quotient_lipschitz_aux {u₁ u₂ v₁ v₂ C : ℝ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hC : |u₂ / v₂| ≤ C) :
    |u₁ / v₁ - u₂ / v₂| ≤ (|u₁ - u₂| + C * |v₁ - v₂|) / |v₁| := by
  have key : u₁ / v₁ - u₂ / v₂ = (u₁ - u₂) / v₁ + (u₂ / v₂) * ((v₂ - v₁) / v₁) := by
    field_simp; ring
  rw [key]
  have hpos : 0 < |v₁| := abs_pos.mpr hv₁
  calc |(u₁ - u₂) / v₁ + (u₂ / v₂) * ((v₂ - v₁) / v₁)|
      ≤ |(u₁ - u₂) / v₁| + |(u₂ / v₂) * ((v₂ - v₁) / v₁)| := abs_add_le _ _
    _ = |u₁ - u₂| / |v₁| + |u₂ / v₂| * (|v₁ - v₂| / |v₁|) := by
        rw [abs_div (u₁ - u₂) v₁, abs_mul, abs_div (v₂ - v₁) v₁, abs_sub_comm v₂ v₁]
    _ ≤ |u₁ - u₂| / |v₁| + C * (|v₁ - v₂| / |v₁|) := by
        gcongr
    _ = _ := by ring

/-- Version with the minimum of the denominators. -/
theorem quotient_lipschitz {u₁ u₂ v₁ v₂ C : ℝ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hC : |u₂ / v₂| ≤ C) :
    |u₁ / v₁ - u₂ / v₂| ≤ (|u₁ - u₂| + C * |v₁ - v₂|) / min |v₁| |v₂| := by
  refine (quotient_lipschitz_aux hv₁ hv₂ hC).trans ?_
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  have hm : 0 < min |v₁| |v₂| := lt_min (abs_pos.mpr hv₁) (abs_pos.mpr hv₂)
  exact div_le_div_of_nonneg_left (by positivity) hm (min_le_left _ _)

open Parameters in
/-- Coefficients `(U_k, W_k)` of the even part: `center k = a · U_k + b · W_k` (`k` odd). They
depend only on `t, q, r, m²` (through `h, A, D, F, I, N, P, Q, R`). -/
def oddCoef (p : Parameters) : ℕ → ℝ × ℝ
  | 1 => (-1, -1)
  | 3 => (-(p.D + p.A), -(p.D + p.A))
  | 5 => (-(p.D * p.A + p.F + 8 * p.h), -(p.D * p.A + p.F + 8 * p.h))
  | 7 => (12 * p.D * p.h - p.F * p.A + p.I * p.h - 8 * p.A * p.h,
          12 * p.D * p.h - p.F * p.A + p.I * p.h - 8 * p.A * p.h)
  | 9 => (12 * p.D * p.h * p.A + 4 * p.F * p.h + p.I * p.h * p.A + 64 * p.h ^ 2,
          12 * p.D * p.h * p.A + 4 * p.F * p.h + p.I * p.h * p.A + 64 * p.h ^ 2 - 4 * p.Q * p.h ^ 2)
  | 11 => (-16 * p.D * p.h ^ 2 + 4 * p.F * p.h * p.A - 16 * p.Q * p.h ^ 2 + 64 * p.h ^ 2 * p.A,
           -16 * p.D * p.h ^ 2 + 4 * p.F * p.h * p.A - 16 * p.Q * p.h ^ 2 + 64 * p.h ^ 2 * p.A
             + (-4 * p.I * p.h ^ 2 - 4 * p.Q * p.h ^ 3 + 16 * p.R * p.h ^ 2))
  | 13 => (p.h ^ 2 * (-16 * p.N * p.R - 16 * p.A * (p.D + p.Q)),
           p.h ^ 2 * (-16 * p.N * p.R - 16 * p.A * (p.D + p.Q))
             + p.h ^ 2 * (16 * p.N * p.R + 16 * p.A * p.P - 4 * p.A * p.I))
  | _ => (0, 0)

theorem center_odd (p : Parameters) (k : ℕ) (hk : k % 2 = 1) (hk13 : k ≤ 13) :
    p.center k = p.a * (oddCoef p k).1 + p.b * (oddCoef p k).2 := by
  interval_cases k <;> first
    | (exfalso; revert hk; decide)
    | (simp only [oddCoef, Parameters.center, Parameters.s]; ring)

/-- `oddCoef` does not depend on `α, β`. -/
theorem oddCoef_ab (p : Parameters) (x y : ℝ) (k : ℕ) :
    oddCoef { p with a := x, b := y } k = oddCoef p k := by
  rcases k with _|_|_|_|_|_|_|_|_|_|_|_|_|_|k <;> rfl

end

end GHUX.Condicion
