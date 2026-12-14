/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SieteStatement
public import Formalizations.Physics.GHUX.SoloOuter

/-!
# Statement of `th:activa` (GHU X, T10): eight active moments

Statement faithful to the paper (`\begin{teorema}[Eight active moments] \label{th:activa}`), over
`Parameters` and `Box` (the box `eq:caja` of the model section). This module contains only
definitions and `Prop`s: there are no pending proofs and no unproved theorems.

Conventions (formalization decisions; the text says «for fixed units and norms»):

* `𝒟 = (M₁,…,M₈)` with `M_k = ((𝓜²)^k)_{νν}` (`Parameters.activeMoment`). `D` indexes `Fin 8`
  with `D i = M_{i+1}`.
* `γ = (f,t,q,r,m)`, `h = (α,β)` (`p.a`, `p.b`). The norms of `γ` and `𝒟` are `ℓ¹`; that of
  `hhᵀ − h'h'ᵀ` is the Frobenius norm (`Solo.frobSq` is its entrywise square: the matrix
  `hhᵀ = [[α²,αβ],[αβ,β²]]` has difference `(a²−c²)²+2(ab−cd)²+(b²−d²)²`). Another choice of norms
  only changes the constant `C`.
* Subbox `m ≥ m_min > 0`: `Parameters.subBox` (vector coordinates) is used through its
  equivalent in `Parameters`: `InSub mmin p := Box p ∧ mmin ≤ p.m`.
* «Interior»: all the inequalities of the box strict and `m > 0`.
* The order statements (`Θ`) are formalized with absolute constants `c₁, c₂ > 0` for all
  `m_min ∈ (0, 1/25]` (for `m_min > 1/25` the subbox is empty). The text says «as both thresholds
  go to zero»; here the version is «for `m_min ≤ 1/25` and `ε ≤ ε₀`», with `ε₀` existential
  and without requiring `m_min` and `ε` to be small simultaneously beyond that.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Activa
open GHUX.Spectral GHUX.Spectral.Parameters

noncomputable section

/-- The eight moments `𝒟 = (M₁,…,M₈)`. `D i = M_{i+1}`. -/
def eightData (p : Parameters) : Fin 8 → ℝ := fun i => p.activeMoment (i.val + 1)

/-- Prefix of seven moments `(M₁,…,M₇)`. -/
def sevenPrefix (p : Parameters) : Fin 7 → ℝ := fun i => p.activeMoment (i.val + 1)

/-- `‖γ−γ'‖` in `ℓ¹`, `γ = (f,t,q,r,m)`. -/
def gdist (p p' : Parameters) : ℝ :=
  |p.f - p'.f| + |p.t - p'.t| + |p.q - p'.q| + |p.r - p'.r| + |p.m - p'.m|

/-- `‖h−h'‖` in `ℓ¹`, `h = (α,β)`. -/
def hdist (p p' : Parameters) : ℝ := |p.a - p'.a| + |p.b - p'.b|

/-- `‖hhᵀ−h'h'ᵀ‖_F`. -/
def frobDist (p p' : Parameters) : ℝ := Real.sqrt (Solo.frobSq p.a p.b p'.a p'.b)

/-- `‖𝒟−𝒟'‖` in `ℓ¹`. -/
def ddist (p p' : Parameters) : ℝ := ∑ i : Fin 8, |eightData p i - eightData p' i|

/-- Subbox `eq:caja ∩ {m ≥ m_min}`. -/
def InSub (mmin : ℝ) (p : Parameters) : Prop := Box p ∧ mmin ≤ p.m

/-- Interior of the box with `m > 0`. -/
def InteriorPos (p : Parameters) : Prop :=
  500 < p.f ∧ p.f < 5000 ∧ 2/5 < p.t ∧ p.t < 6/5 ∧ 1/10 < p.q ∧ p.q < 2/5 ∧
  1/5 < p.r ∧ p.r < 1/2 ∧ 0 < p.m ∧ p.m < 1/25 ∧ 0 < p.a ∧ p.a < 1/5000 ∧
  0 < p.b ∧ p.b < 1/100000

/-- Clause 1: in the box with `m > 0`, `𝒟` determines the seven parameters. -/
def ActivaInjective : Prop :=
  ∀ p p' : Parameters, BoxPos p → BoxPos p' → eightData p = eightData p' → p = p'

/-- `C` is an admissible constant of `eq:soloactiva` on the subbox `m ≥ mmin`. -/
def SoloConst (mmin C : ℝ) : Prop :=
  ∀ p p' : Parameters, InSub mmin p → InSub mmin p' →
    gdist p p' + frobDist p p' ≤ C * ddist p p'

/-- Clause 2: on each subbox `m ≥ m_min > 0` there is a `C` satisfying `eq:soloactiva`. -/
def ActivaLipschitz : Prop := ∀ mmin : ℝ, 0 < mmin → ∃ C : ℝ, SoloConst mmin C

/-- Clause 3: the seven-moment prefix fails even in the interior:
there are two distinct points of the interior with the same `M₁,…,M₇`. -/
def PrefixFails : Prop :=
  ∃ p p' : Parameters, InteriorPos p ∧ InteriorPos p' ∧ p ≠ p' ∧
    sevenPrefix p = sevenPrefix p'

/-- Clause 4: the best `C` of `eq:soloactiva` is `Θ(m_min⁻²)`. -/
def ActivaCostOrder : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ mmin : ℝ, 0 < mmin → mmin ≤ 1/25 →
    (∀ C : ℝ, SoloConst mmin C → c₁ * mmin⁻¹ ^ 2 ≤ C) ∧
    (∃ C : ℝ, SoloConst mmin C ∧ C ≤ c₂ * mmin⁻¹ ^ 2)

/-- Clause 5: the optimal Hölder exponent for `h` is `1/2`: it is attained and
no `θ > 1/2` works, on each subbox `0 < m_min ≤ 1/25`. -/
def ActivaHolder : Prop :=
  ∀ mmin : ℝ, 0 < mmin → mmin ≤ 1/25 →
    (∃ C : ℝ, ∀ p p' : Parameters, InSub mmin p → InSub mmin p' →
        hdist p p' ≤ C * ddist p p' ^ ((1:ℝ)/2)) ∧
    ∀ θ : ℝ, 1/2 < θ → ¬ ∃ C : ℝ, ∀ p p' : Parameters, InSub mmin p → InSub mmin p' →
        hdist p p' ≤ C * ddist p p' ^ θ

/-- `C` is a Lipschitz cost for `h` with `α+β ≥ ε` on the subbox `m ≥ mmin`. -/
def HConst (mmin ε C : ℝ) : Prop :=
  ∀ p p' : Parameters, InSub mmin p → InSub mmin p' → ε ≤ p.a + p.b → ε ≤ p'.a + p'.b →
    hdist p p' ≤ C * ddist p p'

/-- Clause 6: with `α+β ≥ ε` the optimal Lipschitz cost of recovering `h` is
`Θ(m_min⁻² ε⁻¹)`. -/
def ActivaThreshold : Prop :=
  ∃ c₁ c₂ ε₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < ε₀ ∧ ∀ mmin ε : ℝ, 0 < mmin → mmin ≤ 1/25 →
    0 < ε → ε ≤ ε₀ →
    (∀ C : ℝ, HConst mmin ε C → c₁ * (mmin⁻¹ ^ 2 * ε⁻¹) ≤ C) ∧
    (∃ C : ℝ, HConst mmin ε C ∧ C ≤ c₂ * (mmin⁻¹ ^ 2 * ε⁻¹))

/-- The complete `th:activa`: the six clauses. -/
def ActivaStatement : Prop :=
  ActivaInjective ∧ ActivaLipschitz ∧ PrefixFails ∧ ActivaCostOrder ∧ ActivaHolder ∧
    ActivaThreshold

end

end GHUX.Activa
