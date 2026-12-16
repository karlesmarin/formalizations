/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CotaMoore
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.UmbralesPareja
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Cota de orden de la pareja en grafos de grado medio al menos tres

Para un grafo simple finito no vacío de cintura al menos g≥3
y grado medio al menos tres se prueba que su orden alcanza el objetivo
con p=0 o p=1. Se eliminan sucesivamente vértices de grado cero o uno
sin disminuir la cintura ni rebajar el grado medio por debajo de tres.
En la unión de dos caminos, los vértices de grado uno corresponden
a los extremos comunes que se recortan en el artículo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Eliminación de la premisa de grado mínimo en la rama densa del teorema principal.

## Main results

* `dense_bound`: Recorte de vértices de grado bajo e inducción en el orden.
* `dense_graph`: La cota de orden se deduce del grado medio y la cintura.
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Moore
open scoped ENat Classical

variable {g p n : Nat}

theorem dense_bound (hg : 3 ≤ g) (hp : p ≤ 1) (N : Nat) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      0 < Fintype.card V → Fintype.card V ≤ N → (g : ℕ∞) ≤ G.egirth →
      3*Fintype.card V ≤ 2*Nat.card G.edgeSet → value g p ≤ Fintype.card V := by
  induction N with
  | zero =>
    intro V fin G pos bound
    omega
  | succ N ih =>
    intro V fin G pos bound gir deg
    by_cases delta : ∀ v, 2 ≤ G.degree v
    · have h : Nonempty V := Fintype.card_pos_iff.mp pos
      have avg : 3*Fintype.card V ≤ ∑ v, G.degree v := by
        rwa [G.sum_degrees_eq_twice_card_edges,edgeFinset_card,← Nat.card_eq_fintype_card (α := G.edgeSet)]
      have m := moore_pair hg gir delta avg
      rw [Nat.card_eq_fintype_card] at m
      exact moore_value hg hp m.1 m.2
    push Not at delta
    obtain ⟨x,hx⟩ := delta
    have card : Fintype.card (↥({x}ᶜ : Set V)) = Fintype.card V - 1 := by
      rw [Fintype.card_compl_set,@Fintype.card_unique (↥({x} : Set V))]
    have big : 1 < Fintype.card V := by
      by_contra! h
      have small := card_edgeFinset_le_card_choose_two (G := G)
      rw [show Fintype.card V = 1 by omega,edgeFinset_card,← Nat.card_eq_fintype_card] at small
      have zero : Nat.choose 1 2 = 0 := by decide
      omega
    let H := G.induce {x}ᶜ
    have size : Nat.card H.edgeSet = Nat.card G.edgeSet - G.degree x := by
      have t := (G.card_edgeFinset_induce_compl_singleton x).trans
        (G.card_edgeFinset_deleteIncidenceSet x)
      rw [edgeFinset_card,edgeFinset_card,← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card] at t
      exact t
    have low : (g : ℕ∞) ≤ H.egirth := gir.trans (Copy.induce G {x}ᶜ).isContained.egirth_le
    exact (ih _ H (by omega) (by omega) low (by rw [size]; omega)).trans (by omega)

theorem dense_graph {V : Type} [Fintype V] (G : SimpleGraph V)
    (hg : 3 ≤ g) (hp : p ≤ 1) (pos : 0 < Nat.card V) (gir : (g : ℕ∞) ≤ G.egirth)
    (deg : 3*Nat.card V ≤ 2*Nat.card G.edgeSet) : value g p ≤ Nat.card V := by
  rw [Nat.card_eq_fintype_card (α := V)] at pos deg ⊢
  exact dense_bound hg hp _ V G pos le_rfl gir deg

end Multiplicidad.Pareja
