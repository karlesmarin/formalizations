/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoDual3

/-!
# `th:peso` (2), reading identities over a commutative ring (GHU X, T8)

The relations `read1, read3, read5, read7` of `GHUX.SpectralScale` and the triangular step of
`GHUX.SpectralPrefix` (`raw_step`), over any `ℝ`-algebra, to be used with dual numbers.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso

noncomputable section

section Generic
variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- `k`-th coefficient with `s = α+β`, `v = αβ`. -/
def dd (f t q r N a b : R) (k : ℕ) : R := dataR f t q r N (a + b) (a * b) b k

theorem read1R (f t q r N a b : R) :
    dd f t q r N a b 1 = -(f * (a + b)) := by
  simp [dd, dataR, rawR, cR]
  ring

theorem read3R (f t q r N a b : R) :
    dd f t q r N a b 3 =
      dd f t q r N a b 1 * (dd f t q r N a b 2
        + (f ^ 2 * (4 + t ^ 2) - f ^ 2 * (a * b))) := by
  simp only [dd, dataR, rawR, cR, DR, AR]
  ring

theorem read5R (f t q r N a b : R) :
    dd f t q r N a b 5 =
      dd f t q r N a b 1 * dd f t q r N a b 4
        + (f ^ 2 * (4 + t ^ 2) - f ^ 2 * (a * b)) * dd f t q r N a b 3
        + f ^ 2 * t ^ 2 * (8 * f ^ 2 - f ^ 2 * (a * b)) *
          dd f t q r N a b 1 := by
  simp only [dd, dataR, rawR, cR, DR, FR, AR]
  ring

theorem read7R (f t q r N a b : R) :
    dd f t q r N a b 7 =
      dd f t q r N a b 1 * dd f t q r N a b 6
        + (f ^ 2 * (4 + t ^ 2) - f ^ 2 * (a * b)) * dd f t q r N a b 5
        + f ^ 2 * t ^ 2 * (8 * f ^ 2 - f ^ 2 * (a * b)) *
          dd f t q r N a b 3
        + f ^ 2 * t ^ 2 * (8 * f ^ 2 - f ^ 2 * (a * b)) * (f ^ 2 * (4 + t ^ 2)) *
          dd f t q r N a b 1 := by
  simp only [dd, dataR, rawR, cR, DR, FR, IR, AR]
  ring

omit [Algebra ℝ R] in
theorem rawR_step (A : R) (c c' : ℕ → R) (k : ℕ) (hk : k ≤ 9) (h : ∀ i < k, c i = c' i)
    (hr : rawR A c k = rawR A c' k) : c k = c' k := by
  have e : ∀ i, i < k → c' i = c i := fun i hi => (h i hi).symm
  interval_cases k <;> simp (disch := omega) only [rawR, e] at hr <;> linear_combination hr

omit [Algebra ℝ R] in
theorem centers_eq (A : R) (c c' : ℕ → R) (hr : ∀ k ≤ 9, rawR A c k = rawR A c' k) :
    ∀ k ≤ 9, c k = c' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih => exact fun hk => rawR_step A c c' k hk (fun i hi => ih i hi (by omega)) (hr k hk)

end Generic

end

end GHUX.Spectral.Peso
