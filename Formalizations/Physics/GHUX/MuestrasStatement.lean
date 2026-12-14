/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.MuestrasWindow
public import Formalizations.Physics.GHUX.SpectralParameters
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Statement of `th:muestras` (GHU X, T12): eight far windows

Statement faithful to the paper, over the `Parameters` of `GHUX.SpectralParameters` (box
`eq:caja` of the model section).

Conventions (formalization decisions, they do not change the statement):

* `K(s) = Σ_j w_j μ_j² / (s + μ_j²)` with `w_j` the squared modulus of the active component of
  the mass state `μ_j` is the entry `(ν,ν)` of `A (s + A)⁻¹` with `A = 𝓜²` (physical matrix,
  real symmetric): `response`. `s` is the squared transfer.
* A *reading* is the average of `K` against a known probability on a compact interval of `s`;
  points are allowed and the intervals are disjoint: `Window`, `Design`.
* `(γ, hh^T)` with `γ = (f,t,q,r,m)` and `h = (α,β)^T`. The distance is `‖Δγ‖ + ‖Δ(hh^T)‖_F`
  (Euclidean norm for `γ`, Frobenius for `hh^T`): `paramDist`. Changing the norm does not alter
  any of the three clauses (the norms are equivalent and only existence/order of magnitude of the
  constants is claimed).
* Subbox `m ≥ m_min`: `SubBox`.
* «Lipschitz inverse for `(γ,hh^T)`»: there exists `L` with `paramDist p q ≤ L ‖R p - R q‖` on the
  subbox. The constant depends on the design («for each fixed design...»), not on `p, q`.
* «Fails to be injective»: the map `p ↦ (readings)` is not injective on the subbox (in the box
  `p ↔ (γ, hh^T)` is bijective because `α, β ≥ 0`).
* «Optimal cost»: infimum of the valid Lipschitz constants; `Θ(L^8)` is `Asymptotics.IsTheta`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Muestras

open MeasureTheory Set Asymptotics Filter GHUX.Spectral GHUX.RingMatrix

noncomputable section

/-- `K_p(s) = Σ_j w_j μ_j² / (s + μ_j²) = (A (s + A)⁻¹)_{νν}` with `A = 𝓜²`, `ν = Sum.inl 0`. -/
def response (p : Parameters) (s : ℝ) : ℝ :=
  (((p.physical ^ 2) * ((s : ℂ) • (1 : Matrix Site Site ℂ) + p.physical ^ 2)⁻¹)
    (Sum.inl 0) (Sum.inl 0)).re

/-- `γ = (f,t,q,r,m)`. -/
def gammaVec (p : Parameters) : Fin 5 → ℝ := ![p.f, p.t, p.q, p.r, p.m]

/-- `h h^T` with `h = (α,β)^T`. -/
def hhMat (p : Parameters) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => (![p.a, p.b] i) * (![p.a, p.b] j)

/-- `‖Δγ‖ + ‖Δ(hh^T)‖_F`. -/
def paramDist (p q : Parameters) : ℝ :=
  Real.sqrt (∑ i, (gammaVec p i - gammaVec q i) ^ 2) +
    Real.sqrt (∑ i, ∑ j, (hhMat p i j - hhMat q i j) ^ 2)

/-- Subbox `eq:caja ∩ {m ≥ m_min}`. -/
def SubBox (mmin : ℝ) : Set Parameters := {p | Box p ∧ mmin ≤ p.m}

/-- Readings of the family of windows `W` at the point `p`. -/
def readingsW {n : ℕ} (W : Fin n → Window) (p : Parameters) : Fin n → ℝ :=
  fun i => (W i).read (response p)

/-- Valid Lipschitz constants of the inverse of the readings `W` on the subbox. -/
def LipSet (mmin : ℝ) {n : ℕ} (W : Fin n → Window) : Set ℝ :=
  {L | 0 ≤ L ∧ ∀ p ∈ SubBox mmin, ∀ q ∈ SubBox mmin,
    paramDist p q ≤ L * ‖readingsW W p - readingsW W q‖}

/-- Optimal cost (the best Lipschitz constant). -/
def lipCost (mmin : ℝ) {n : ℕ} (W : Fin n → Window) : ℝ := sInf (LipSet mmin W)

namespace Window

/-- Dilation `s ↦ L s` of the windows and of their measures at once (`L ≤ 0` is left unchanged:
only `L → ∞` matters). -/
def dilate' (L : ℝ) (w : Window) : Window :=
  if h : 0 < L then w.dilate L h else w

end Window

/-- Dilation of a family of windows. -/
def dilateW {n : ℕ} (L : ℝ) (W : Fin n → Window) : Fin n → Window := fun i => (W i).dilate' L

/-- **Clause 1** of `th:muestras`: any eight readings in `(S₀,∞)` (disjoint windows with arbitrary
probabilities, points included) give a Lipschitz inverse for `(γ, hh^T)` on the subbox
`m ≥ m_min`. The constant depends on the design. -/
def Inverse8 (mmin S₀ : ℝ) : Prop := ∀ D : Design 8 S₀, (LipSet mmin D.win).Nonempty

/-- **Clause 2**: any seven readings in the same region `(S₀,∞)` are not injective on the
subbox. -/
def Fail7 (mmin S₀ : ℝ) : Prop := ∀ D : Design 7 S₀, ¬ Set.InjOn (readingsW D.win) (SubBox mmin)

/-- **Clause 3**: if the windows and their measures are dilated together by `s ↦ L s`, the optimal
cost with eight is `Θ(L^8)` as `L → ∞` (for each design of eight). -/
def Cost8 (mmin S₀ : ℝ) : Prop := ∀ D : Design 8 S₀,
  (fun L : ℝ => lipCost mmin (dilateW L D.win)) =Θ[atTop] fun L : ℝ => L ^ 8

/-- **`th:muestras`**, for a fixed `m_min`: there exists `S₀` such that the three clauses
`Inverse8`, `Fail7` and `Cost8` hold. -/
def ThMuestras (mmin : ℝ) : Prop :=
  ∃ S₀ : ℝ, 0 < S₀ ∧ Inverse8 mmin S₀ ∧ Fail7 mmin S₀ ∧ Cost8 mmin S₀

/-- Complete statement: `0 < m_min < 0.04`. -/
def ThMuestrasStatement : Prop := ∀ mmin : ℝ, 0 < mmin → mmin < 1 / 25 → ThMuestras mmin

end

end GHUX.Muestras
