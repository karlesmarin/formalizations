/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralParameters
public import Mathlib.Topology.Basic

/-!
# Statement of `th:siete` (GHU X, T9): seven data for seven parameters

Statements faithful to the text of `th:siete`, over `Parameters` and `Box` (the box `eq:caja` of
the model section). This module contains only the definitions (the statements and their proofs
are in `SieteFinal.lean`).

Conventions (formalization decisions, they do not change the statement):

* `p_k = tr(𝓜^k)` is the trace of the `k`-th power of the physical matrix `𝓜 = f M` (real part;
  the matrix is real symmetric), with the signs already contained in the eigenvalues.
* Active moments: `M_k = Σ_j w_j μ_j^{2k}`, that is `M_k = ((𝓜²)^k)_{νν}` with `ν = Sum.inl 0`
  the site with the Dirac mass `m`. In the paper, `eq:momento`: `M_1 = f² m²`.
* «The data determine the seven parameters» is injectivity of the data map on
  `{Box ∧ m > 0}` (the seven parameters are `(f,t,q,r,m,α,β)`).
* «Uniformly Lipschitz inverse»: there exists `L` (depending only on `m_min`) with
  `dist_ℓ¹(parameters) ≤ L · dist_ℓ¹(data)` for every pair of the box with `m ≥ m_min`.
* «Seven is the minimal number»: there is no continuous injective map from a nonempty open set of
  `ℝ⁷` into `ℝ⁶` (invariance of domain; to be proved in a separate development). The text says
  «minimal number of continuous scalar data on an open set of parameters»; it is formalized for
  any open set of `ℝ⁷`, not only for the box.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral
namespace Parameters
open GHUX.RingMatrix

noncomputable section

/-- Sum of powers `p_k = tr(𝓜^k)` of the physical matrix. -/
def traceSum (p : Parameters) (k : ℕ) : ℝ := ((p.physical ^ k).trace).re

/-- Active moment `M_k = ((𝓜²)^k)_{νν}`, `ν = Sum.inl 0`. -/
def activeMoment (p : Parameters) (k : ℕ) : ℝ :=
  (((p.physical ^ 2) ^ k) (Sum.inl 0) (Sum.inl 0)).re

/-- The seven data `(p₁,p₂,p₄,p₉,M₁,M₂,M₃)` of `eq:siete`. -/
def sevenData (p : Parameters) : Fin 7 → ℝ :=
  ![p.traceSum 1, p.traceSum 2, p.traceSum 4, p.traceSum 9,
    p.activeMoment 1, p.activeMoment 2, p.activeMoment 3]

/-- Box `eq:caja` with `m > 0`. -/
def BoxPos (p : Parameters) : Prop := Box p ∧ 0 < p.m

/-- The seven parameters as a vector `(f,t,q,r,m,α,β)`. -/
def ofVec (x : Fin 7 → ℝ) : Parameters := ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6⟩

/-- Map of data on the parameter vector; it is the map `f` to which
`GHUX.General.exists_inverse_lipschitz` is applied. -/
def dataMap (x : Fin 7 → ℝ) : Fin 7 → ℝ := (ofVec x).sevenData

/-- Compact subbox `eq:caja ∩ {m ≥ m_min}` in vector coordinates. -/
def subBox (mmin : ℝ) : Set (Fin 7 → ℝ) :=
  {x | Box (ofVec x) ∧ mmin ≤ (ofVec x).m}

end

end Parameters

end GHUX.Spectral
