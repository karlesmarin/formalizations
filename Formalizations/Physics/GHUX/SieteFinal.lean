/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SieteDeriv
public import Formalizations.Physics.GHUX.SieteLipschitz
public import Formalizations.Physics.GHUX.SieteMain

/-!
# `th:siete` (GHU X, T9): faithful statements and proofs

Statements of the paper's `th:siete`. Definitions (`traceSum`, `activeMoment`, `sevenData`,
`BoxPos`, `ofVec`, `dataMap`, `subBox`) are in `SieteStatement.lean`.

The third sentence of `th:siete` (minimality) is not in this module: its proof is outside this
batch. Statement, with the same text: for every nonempty open set `U ⊆ ℝ⁷` there is no continuous
map `g : ℝ⁷ → ℝ⁶` that is injective on `U`, by invariance of domain.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

set_option linter.unusedVariables false

namespace GHUX.Spectral
noncomputable section

open Parameters

/-- `th:siete`, first sentence: in the box with `m > 0` the seven data determine the seven
parameters. Includes `α = β = 0`, which is part of the box. -/
theorem siete_injective {p q : Parameters} (hp : BoxPos p) (hq : BoxPos q)
    (h : p.sevenData = q.sevenData) : p = q := by
  exact siete_inj hp hq h

/-- Case `α = β = 0` of `th:siete` («also for `α=β=0`»). It is deduced from `siete_injective`. -/
theorem siete_injective_dirac {p q : Parameters} (hp : BoxPos p) (hq : BoxPos q)
    (_ : p.a = 0 ∧ p.b = 0) (h : p.sevenData = q.sevenData) : p = q :=
  siete_injective hp hq h

/-- `th:siete`, second sentence: on each subbox `m ≥ m_min > 0` the inverse is uniformly
Lipschitz (sup norms on `ℝ⁷`). It is the conclusion of `GHUX.General.exists_inverse_lipschitz`
with `K = subBox mmin` and `f = dataMap`; its hypotheses (strict derivative, injective derivative
on `K`, `InjOn`) are the remaining rank gap. -/
theorem siete_lipschitz {mmin : ℝ} (hm : 0 < mmin) :
    ∃ C : ℝ, ∀ x ∈ subBox mmin, ∀ y ∈ subBox mmin, ‖x - y‖ ≤ C * ‖dataMap x - dataMap y‖ :=
  siete_lipschitz_of_rank hm (f' := fun x => fderiv ℝ dataMap x)
    (fun x _ => dataMap_hasStrictFDerivAt x)
    (fun x hx => (injective_iff_map_eq_zero _).mpr (fun v h => fderiv_ker hm hx h))

end

end GHUX.Spectral
