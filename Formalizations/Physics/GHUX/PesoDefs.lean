/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralParameters
public import Formalizations.Physics.GHUX.SpectralPrefix
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Definitions of `lem:peso` and `th:peso` (GHU X, T8)

Definitions of the statements, faithful to the text of the paper, over `Parameters` and `Box`
(the statements are in `GHUX.PesoStatement`; gaps listed in `T8/HUECOS.md`).

* `lem_peso`: `paper/cotasactivas.tex`, lines 10-14.
* `th_peso_*`: `paper/peso.tex`, lines 9-22.

Conventions (formalization decisions, they do not change the statement):

* "Conservative case" is `a = 0 ∧ b = 0` (both insertions zero).
* The datum `Z_a = f²(c²+q²)` with `c = 1/4` (`paper/modelo.tex`, mass matrix).
* "Signed power sums" of the thirteen masses: `tr (M^k)` of the physical matrix, real part.
  The sums of the `c_i²` are `tr(M^(2k))/2` (the masses come in pairs `±c_i` and a zero).
* "Globally Lipschitz inverse with uniform constant": there is `L` with
  `‖coordinates‖₁ ≤ L ‖data‖₁` for every pair of the box (fixed ℓ¹ norms, equivalent to any other).
* The coordinate map of the lemma `phi` is the polynomial in `(f,t,q,r,m²)` of the even data
  `data 2, 4, 6, 8` with `a = b = 0`; `phi_coord` links it with `Parameters.data`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
namespace Parameters

noncomputable section

/-- Active datum `Z_a = f²(c²+q²)` with `c = 1/4`, extended to `m = 0`
(`paper/peso.tex`, lines 5-7). -/
def Za (p : Parameters) : ℝ := p.f ^ 2 * ((1/4 : ℝ) ^ 2 + p.q ^ 2)

/-- Signed `k`-th power sum of the thirteen masses (eigenvalues of the physical matrix). -/
def powerSum (p : Parameters) (k : ℕ) : ℝ := ((p.physical ^ k).trace).re

/-- `k`-th power sum of the six squared masses `c_i²`:
`Σ c_i^(2k) = tr(M^(2k)) / 2`. -/
def sqSum (p : Parameters) (k : ℕ) : ℝ := powerSum p (2 * k) / 2

/-- Conservative case: both insertions zero. -/
def Conservative (p : Parameters) : Prop := p.a = 0 ∧ p.b = 0

/-- Geometric coordinates `(f,t,q,r,m²)`. -/
def coord (p : Parameters) : Fin 5 → ℝ := ![p.f, p.t, p.q, p.r, p.m ^ 2]

/-- The same coordinates `(f,t,q,r,m²)`. -/
def SameCoord (p q : Parameters) : Prop :=
  p.f = q.f ∧ p.t = q.t ∧ p.q = q.q ∧ p.r = q.r ∧ p.m ^ 2 = q.m ^ 2

/-- The same seven parameters except `m`, which enters through `m²`: `(f,t,q,r,m²,α,β)`. -/
def SameCoordIns (p q : Parameters) : Prop := SameCoord p q ∧ p.a = q.a ∧ p.b = q.b

/-- ℓ¹ distance between coordinates `(f,t,q,r,m²)`. -/
def coordDist (p q : Parameters) : ℝ :=
  |p.f - q.f| + |p.t - q.t| + |p.q - q.q| + |p.r - q.r| + |p.m ^ 2 - q.m ^ 2|

/-- ℓ¹ distance between coordinates `(f,t,q,r,m²,α,β)`. -/
def coordDistIns (p q : Parameters) : ℝ := coordDist p q + |p.a - q.a| + |p.b - q.b|

/-- ℓ¹ distance between the data of the case without insertions: `Z_a` and the first four
sums of the `c_i²`. -/
def dataDist1 (p q : Parameters) : ℝ :=
  |p.Za - q.Za| + ∑ k ∈ Finset.Icc 1 4, |sqSum p k - sqSum q k|

/-- ℓ¹ distance between the data with insertions: `Z_a` and the first nine signed sums. -/
def dataDist2 (p q : Parameters) : ℝ :=
  |p.Za - q.Za| + ∑ k ∈ Finset.Icc 1 9, |powerSum p k - powerSum q k|

/-- Data map of the lemma, polynomial in `x = (f,t,q,r,N)` with `N = m²`:
`(Z_a, data 2, data 4, data 6, data 8)` with `a = b = 0`, from `center`/`raw`
(`GHUX.Spectral.Parameters`) rewritten with `N` free so that the box can be closed at `m = 0`. -/
def phi (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let f := x 0
  let t := x 1
  let q := x 2
  let r := x 3
  let N := x 4
  let h := t ^ 2
  let A := 4 + h
  let Q := q ^ 2
  let R := r ^ 2
  let P := Q + R
  let D := A - 1/16 - (N + P)
  let F := N * R + Q * R - A * P - q * r - 20 * h
  let I := 8 * P + q * r - Q * R
  ![f ^ 2 * ((1/4 : ℝ) ^ 2 + q ^ 2),
    f ^ 2 * (D - 6 * A),
    f ^ 4 * (F - 5 * A * D + 15 * A ^ 2),
    f ^ 6 * ((-20 * D * h - I * h) - 4 * A * F + 10 * A ^ 2 * D - 20 * A ^ 3),
    f ^ 8 * ((-12 * F * h - 160 * h ^ 2) - 3 * A * (-20 * D * h - I * h)
      + 6 * A ^ 2 * F - 10 * A ^ 3 * D + 15 * A ^ 4)]

/-- Image in `ℝ⁵` of the conservative box: `Box p` with `a = b = 0`, in coordinates
`(f,t,q,r,m²)` (it includes `m = 0`, the closed box of `paper/peso.tex`, lines 5-7). -/
def ConsBox : Set (Fin 5 → ℝ) := {x | ∃ p : Parameters, Box p ∧ Conservative p ∧ coord p = x}

/-- The map `phi` reproduces `Z_a` and the even coefficients `data 2,4,6,8` of `F_0`
(conservative centre `a = b = 0`). -/
theorem phi_coord (p : Parameters) (hp : Conservative p) :
    phi (coord p) = ![p.Za, p.data 2, p.data 4, p.data 6, p.data 8] := by
  obtain ⟨ha, hb⟩ := hp
  ext i
  fin_cases i <;>
    simp [phi, coord, Za, data, raw, center, D, F, I, N, P, Q, R, A, h, v, ha, hb]

end

end Parameters
end GHUX.Spectral
