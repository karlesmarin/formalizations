/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.AccionesFinitas.PanelMinimo
public import Formalizations.AccionesFinitas.CuatroYTres
public import Mathlib.Data.ENat.Lattice
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The sequent accepted by the devices and failing on the regular action

The geometric sequent ⊤ ⊢ₓ ⋁_{v ≠ 0} v·x = x is read in a V-set, that is, a type with an action of V:
it is `PanelMinimo.FixedSomewhere`. With at least three switches it holds in every object of the initial
catalogue and of both optimal extensions, and the smallest V-set where it fails has as many points as V
has elements.

## Main results

* `every_object`: it holds in the initial catalogue, the five-state action and the pair of sizes four
  and three.
* `smallest_countermodel`: the smallest V-set where it fails has 2^r points.
* `two_buttons_fails`: with two switches a quotient of the catalogue already fails it.
-/

@[expose] public section

namespace Externo

open PanelMinimo Aridades CuatroEstados CuatroYTres

variable {I D : Type}

theorem regular_action : Action (fun v x : V I => x + v) :=
  ⟨fun x => add_zero x,fun u v x => show x + v + u = x + (u + v) by abel⟩

/-- Every V-set, finite or infinite, where the sequent fails has at least 2^r points, and the
regular action has exactly that many. -/
theorem smallest_countermodel [Fintype I] :
    IsLeast {n : ℕ∞ | ∃ (X : Type) (m : V I → X → X),
      Action m ∧ ¬ FixedSomewhere m ∧ ENat.card X = n} ((2 ^ Fintype.card I : ℕ) : ℕ∞) := by
  classical
  refine ⟨⟨V I,_,regular_action,regular_fails.2,?_⟩,?_⟩
  · rw [ENat.card_eq_coe_fintype_card,regular_fails.1]
  · rintro n ⟨X,m,a,bad,rfl⟩
    rcases finite_or_infinite X with h | h
    · have := Fintype.ofFinite X
      rw [ENat.card_eq_coe_fintype_card]
      exact_mod_cast le_of_not_gt (fun less => bad (small_action m a.zero a.add less))
    · rw [ENat.card_eq_top_of_infinite]
      exact le_top

/-- Every object of the initial catalogue and of the two optimal extensions satisfies the sequent. -/
theorem every_object [Fintype I] (three : 3 ≤ Fintype.card I)
    (P : D → Reconstruccion.Plane I) (a : V I →+ B) :
    (∀ T, catalog P T → FixedSomewhere (step T)) ∧
    FixedSomewhere (CincoEstados.act a) ∧
    ∀ i, FixedSomewhere (duo a i).run := by
  have big : 8 ≤ 2 ^ Fintype.card I := Nat.pow_le_pow_right (by decide : 2 > 0) three
  refine ⟨catalog_obeys P three,?_,fun i => ?_⟩
  · have act := CincoEstados.action a
    exact small_action _ act.1 act.2 (by rw [CincoEstados.size]; omega)
  · have size : count (duo a i) < 2 ^ Fintype.card I := by
      have s := sizes a
      cases i <;> omega
    exact small_action _ (duo a i).law.zero (duo a i).law.add size

/-- The bound on the number of switches cannot be removed. -/
theorem two_buttons_fails (p : Reconstruccion.Plane (Fin 2)) :
    ¬ FixedSomewhere (step (table p)) := by
  intro h
  obtain ⟨v,ne,fixed⟩ := h (0,0)
  have onto : Function.Surjective (Reconstruccion.obs p) := fun y => by
    obtain ⟨w,h₁,h₂⟩ := p.onto y.1 y.2
    exact ⟨w,Prod.ext h₁ h₂⟩
  have inj : Function.Injective (Reconstruccion.obs p) :=
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto,by simp⟩).1
  apply ne
  apply inj
  have zero : Reconstruccion.obs p 0 = 0 := by
    simp [Reconstruccion.obs,Reconstruccion.ev,Prod.ext_iff]
  rw [zero]
  change (0,0) + (Reconstruccion.obs p v) = (0,0) at fixed
  exact (zero_add _).symm.trans fixed

#print axioms regular_action
#print axioms smallest_countermodel
#print axioms every_object
#print axioms two_buttons_fails

end Externo
