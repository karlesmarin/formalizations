/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Middle
public import Formalizations.Physics.GHUX.SingularModel

/-!
# Classification of three families by the local slopes

For either of the two sectors and a real triple ordered increasingly the complete equivalence is
proved. The singular branch uses the two nullities. The regular one uses the product condition,
the two extreme bounds and the additional condition on repeated slopes. The scope is the problem
of local kernels with free coefficients.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Boundary
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

open scoped ComplexOrder

variable {x : Fin 3 → ℝ}

theorem odds_antitone (ho : Monotone x) (hi : Interior x) : Antitone (odds x) := by
  intro i j hij
  rw [odds,odds,div_le_div_iff₀ (hi j).1 (hi i).1]
  linarith [ho hij]

theorem three_branches (l : Bool) (ho : Monotone x) :
    Realized l x ↔ Endpoints x ∨ (Interior x ∧ Criterion l (odds x)) := by
  constructor
  · rintro ⟨k,M,N,D,h,hx⟩
    by_cases hd : D.det = 0
    · exact Or.inl (singular_endpoints ho h hx hd)
    have hi := regular_interior h hx hd
    exact Or.inr ⟨hi,chart_criterion (odds_antitone ho hi) (to_chart h hx hi)⟩
  · rintro (he|⟨hi,hc⟩)
    · exact realize_endpoints l he
    obtain ⟨k,hk⟩ := criterion_chart (odds_pos hi) hc
    exact of_chart hi hk

end GHUX.Boundary
