/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.LongitudesSimples

/-!
# El mínimo gráfico de rango cuatro y distancia tres es ocho

El grafo K₅ sin las aristas {1,2} y {3,4} tiene rango cuatro,
ocho aristas y cintura al menos tres. Junto con four_lower se prueba
L₄(3)=8 en el modelo de grafos simples finitos, incluso permitiendo
grafos no conexos en la minimización. Es la observación de redondeo
del artículo. El valor real 9/4 del coste normalizado queda fuera.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Realización en cinco vértices y mínimo exacto de la longitud.

## Main results

* `four_size`: Número de aristas del testigo concreto.
* `four_rank`: Primer número de Betti del testigo.
* `four_three`: Valor de L₄(3) en el modelo gráfico.
-/

@[expose] public section

namespace Multiplicidad.Longitudes

open SimpleGraph Multiplicidad.Betti
open scoped ENat

/-- K₅ menos las parejas {1,2} y {3,4}. -/
abbrev exampleFour : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun i j => i = 0 ∨ (i ≤ 2 ∧ 2 < j))

theorem four_size : Nat.card exampleFour.edgeSet = 8 := by
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  decide +kernel

theorem four_support : exampleFour.support = Set.univ := by
  apply Set.eq_univ_of_forall
  intro i
  by_cases e : i = 0
  · subst i
    exact ⟨1,by decide⟩
  exact ⟨0,e,Or.inr (Or.inl rfl)⟩

theorem four_rank : betti exampleFour = 4 := by
  let G := exampleFour.induce exampleFour.support
  let u : exampleFour.support := ⟨0,by rw [four_support]; trivial⟩
  have reaches (v : exampleFour.support) : G.Reachable v u := by
    by_cases h : v.val = 0
    · have eq : v = u := Subtype.ext h
      rw [eq]
    exact Adj.reachable (show G.Adj v u from ⟨h,Or.inr (Or.inl rfl)⟩)
  have size : Nat.card G.ConnectedComponent = 1 := by
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,⟨G.connectedComponentMk u⟩⟩
    exact ConnectedComponent.ind₂ (fun x y =>
      ConnectedComponent.sound ((reaches x).trans (reaches y).symm))
  change Nat.card exampleFour.edgeSet + Nat.card G.ConnectedComponent -
    Nat.card exampleFour.support = 4
  rw [four_size,size,four_support,Nat.card_univ,Nat.card_fin]

theorem four_three_least : IsLeast (Lengths 4 3) 8 := by
  refine ⟨⟨Fin 5,inferInstance,exampleFour,four_rank,?_,four_size⟩,fun _ h => four_lower h⟩
  simpa using (three_le_egirth (G := exampleFour))

theorem four_three : L 4 3 = 8 := four_three_least.csInf_eq

end Multiplicidad.Longitudes
