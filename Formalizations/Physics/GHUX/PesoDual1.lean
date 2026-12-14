/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.PesoNewtonR
public import Formalizations.Physics.GHUX.PesoDefs

/-!
# `th:peso` (2), generic data map over an `ℝ`-algebra (GHU X, T8)

`psiR` is the polynomial map `(f,t,q,r,N,α,β) ↦ (Z_a, T₁,…,T₉)` (`Tₖ` = power sums, by
Newton from the coefficients `data`), defined over any commutative `ℝ`-algebra
so that it can be evaluated in `ℝ[X]` and in the dual numbers.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Peso
open GHUX.Spectral
open GHUX.Spectral.Parameters (powerSum Za)

noncomputable section

section Generic
variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The constant `1/16`. -/
def k16 (R : Type*) [CommRing R] [Algebra ℝ R] : R := algebraMap ℝ R (1/16)

def AR (t : R) : R := 4 + t ^ 2
def DR (t q r N : R) : R := AR t - k16 R - (N + (q ^ 2 + r ^ 2))
def FR (t q r N : R) : R :=
  N * r ^ 2 + q ^ 2 * r ^ 2 - AR t * (q ^ 2 + r ^ 2) - q * r - 20 * t ^ 2
def IR (q r : R) : R := 8 * (q ^ 2 + r ^ 2) + q * r - q ^ 2 * r ^ 2

/-- Centred coefficients up to order nine, with `s = α+β`, `v = αβ`. -/
def cR (t q r N s v b : R) : ℕ → R
  | 0 => 1
  | 1 => -s
  | 2 => DR t q r N + v
  | 3 => -s * (DR t q r N + AR t)
  | 4 => FR t q r N + v * (DR t q r N + t ^ 2)
  | 5 => -s * (DR t q r N * AR t + FR t q r N + 8 * t ^ 2)
  | 6 => -20 * DR t q r N * t ^ 2 - IR q r * t ^ 2
      + v * (DR t q r N * t ^ 2 + FR t q r N + 8 * t ^ 2)
  | 7 => s * (12 * DR t q r N * t ^ 2 - FR t q r N * AR t + IR q r * t ^ 2 - 8 * AR t * t ^ 2)
  | 8 => -12 * FR t q r N * t ^ 2 - 160 * (t ^ 2) ^ 2
      + v * (-12 * DR t q r N * t ^ 2 + FR t q r N * t ^ 2 - IR q r * t ^ 2 + 12 * (t ^ 2) ^ 2)
  | 9 => s * (12 * DR t q r N * t ^ 2 * AR t + 4 * FR t q r N * t ^ 2
      + IR q r * t ^ 2 * AR t + 64 * (t ^ 2) ^ 2) - 4 * b * q ^ 2 * (t ^ 2) ^ 2
  | _ => 0

def rawR (A : R) (c : ℕ → R) : ℕ → R
  | 0 => c 0
  | 1 => c 1
  | 2 => c 2 - 6 * A * c 0
  | 3 => c 3 - 6 * A * c 1
  | 4 => c 4 - 5 * A * c 2 + 15 * A ^ 2 * c 0
  | 5 => c 5 - 5 * A * c 3 + 15 * A ^ 2 * c 1
  | 6 => c 6 - 4 * A * c 4 + 10 * A ^ 2 * c 2 - 20 * A ^ 3 * c 0
  | 7 => c 7 - 4 * A * c 5 + 10 * A ^ 2 * c 3 - 20 * A ^ 3 * c 1
  | 8 => c 8 - 3 * A * c 6 + 6 * A ^ 2 * c 4 - 10 * A ^ 3 * c 2 + 15 * A ^ 4 * c 0
  | 9 => c 9 - 3 * A * c 7 + 6 * A ^ 2 * c 5 - 10 * A ^ 3 * c 3 + 15 * A ^ 4 * c 1
  | _ => 0

/-- `k`-th coefficient (with scale `f`). -/
def dataR (f t q r N s v b : R) (k : ℕ) : R :=
  f ^ k * rawR (AR t) (cR t q r N s v b) k

/-- Power sums from the data (Newton identities). -/
def TnR (d : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => -((n : R) + 1) * d (n + 1) - ∑ i : Fin n, TnR d (i + 1) * d (n - i)

def ZR (f q : R) : R := f ^ 2 * (k16 R + q ^ 2)

/-- Map `(Z_a, T₁, …, T₉)` in coordinates `(f,t,q,r,N,α,β)`. -/
def psiR (x : Fin 7 → R) : Fin 10 → R := fun j =>
  if (j : ℕ) = 0 then ZR (x 0) (x 2)
  else TnR (dataR (x 0) (x 1) (x 2) (x 3) (x 4) (x 5 + x 6) (x 5 * x 6) (x 6)) j

end Generic

end

end GHUX.Spectral.Peso
