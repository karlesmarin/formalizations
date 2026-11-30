/- Compiled use of the SYNAPSE decision-gate interface. -/
module

import Formalizations.Reusable.Logic

open Formalizations.Reusable

/-- A failed obligation forces rejection, regardless of the priority flag. -/
example (p : Bool) :
    SynapseGate.decidir [.pasa, .falla] p = .rechazada :=
  (synapse_reject_iff _ _).2 (by simp)

/-- Passing obligations with no priority flag suffice for acceptance. -/
example : SynapseGate.decidir [.pasa, .pasa] false = .aceptada :=
  (synapse_accept_iff _ _).2 (by simp)

/-- Strengthening each status cannot turn an accepted receipt into an unaccepted one. -/
example (a b : List SynapseGate.Estado) (p : Bool)
    (h : List.Forall₂ (fun x y => SynapseGate.rango x ≤ SynapseGate.rango y) a b)
    (ha : SynapseGate.decidir a p = .aceptada) :
    SynapseGate.decidir b p = .aceptada :=
  (synapse_gate_monotone a b p h).1 ha

/-- The no-acceptance result also applies to a proposed gate outside SYNAPSE. -/
example {M V : Type} (view : M → V) (gate : M → Bool)
    (hview : ∀ m₁ m₂, view m₁ = view m₂ → gate m₁ = gate m₂)
    (truth : M → Prop) (hsound : ∀ m, gate m = true → truth m)
    (m₁ m₂ : M) (hv : view m₁ = view m₂) (hfalse : ¬ truth m₂) :
    gate m₁ = false :=
  synapse_indistinguishable_not_accepted view gate hview truth hsound m₁ m₂ hv hfalse
