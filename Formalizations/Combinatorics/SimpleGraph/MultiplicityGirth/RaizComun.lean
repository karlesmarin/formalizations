/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Una raíz común para todas las componentes

Dado un grafo simple G y un representante en cada componente, se
identifican los representantes en un único vértice. La proyección es
inyectiva en cada componente y es un homomorfismo al grafo proyectado.
Con una elección válida de representantes, este grafo es conexo y tiene
|V| + 1 − c vértices en el caso finito, donde c cuenta todas las componentes,
incluidos los aislados. Para V vacío se obtiene un único vértice. Aquí no
se deduce aún la conservación de las aristas ni de la cintura.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Primer paso de la reducción a grafos conexos de la proposición sistólica.

## Main results

* `fold_same_component`: Inyectividad de la identificación en cada componente.
* `join_card`: Cuenta de vértices tras la identificación de representantes.
* `join_connected`: Conexión a través de la raíz común.
-/

@[expose] public section

namespace Multiplicidad.Conexion

open SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} (G : SimpleGraph V) (r : G.ConnectedComponent → V)

def Root (x : V) : Prop := x = r (G.connectedComponentMk x)

abbrev Join := Option {x : V // ¬ Root G r x}

def foldVertex (x : V) : Join G r :=
  if h : Root G r x then none else some ⟨x,h⟩

theorem fold_nonroot {x y : V} (hx : ¬ Root G r x)
    (e : foldVertex G r x = foldVertex G r y) : x = y := by
  by_cases hy : Root G r y
  · simp [foldVertex,hx,hy] at e
  · simp [foldVertex,hx,hy] at e
    exact e

theorem fold_same_component {x y : V}
    (c : G.connectedComponentMk x = G.connectedComponentMk y)
    (e : foldVertex G r x = foldVertex G r y) : x = y := by
  by_cases hx : Root G r x
  · by_cases hy : Root G r y
    · exact hx.trans ((congrArg r c).trans hy.symm)
    · exact (fold_nonroot G r hy e.symm).symm
  · exact fold_nonroot G r hx e

def foldHom : G →g G.map (foldVertex G r) :=
  ⟨foldVertex G r, fun {_ _} h => map_adj_apply' h
    (fun e => h.ne (fold_same_component G r (ConnectedComponent.sound h.reachable) e))⟩

variable (hr : ∀ c, G.connectedComponentMk (r c) = c)
include hr

theorem root_rep (c : G.ConnectedComponent) : Root G r (r c) := by
  unfold Root
  rw [hr]

theorem join_card [Finite V] :
    Nat.card (Join G r) + Nat.card G.ConnectedComponent = Nat.card V + 1 := by
  let e : {x : V // Root G r x} ≃ G.ConnectedComponent :=
    ⟨fun x => G.connectedComponentMk x.val,fun c => ⟨r c,root_rep G r hr c⟩,
      fun x => Subtype.ext x.property.symm,hr⟩
  have total := Nat.card_congr (Equiv.sumCompl (Root G r))
  rw [Nat.card_sum,Nat.card_congr e] at total
  unfold Join
  rw [Finite.card_option]
  omega

theorem join_connected : (G.map (foldVertex G r)).Connected := by
  have base (x : V) : (G.map (foldVertex G r)).Reachable (foldVertex G r x) none := by
    have reach : G.Reachable x (r (G.connectedComponentMk x)) :=
      ConnectedComponent.exact (hr _).symm
    have h := reach.map (foldHom G r)
    change (G.map (foldVertex G r)).Reachable (foldVertex G r x)
      (foldVertex G r (r (G.connectedComponentMk x))) at h
    rw [show foldVertex G r (r (G.connectedComponentMk x)) = none from
        dite_eq_left (root_rep G r hr _)] at h
    exact h
  have all (z : Join G r) : (G.map (foldVertex G r)).Reachable z none := by
    cases z with
    | none => exact Reachable.rfl
    | some x => simpa [foldVertex,x.property] using base x.val
  exact ⟨fun x y => (all x).trans (all y).symm⟩

end

end Multiplicidad.Conexion
