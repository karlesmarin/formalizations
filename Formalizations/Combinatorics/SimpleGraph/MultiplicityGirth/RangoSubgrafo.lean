/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RangoUnion
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Set.Card

/-!
# Subgrafo de rango prescrito

En un grafo simple finito se alcanza cualquier rango entre cero y su primer
número de Betti por supresión sucesiva de aristas. Al pasar al soporte,
las componentes que no tienen representante en el soporte anterior se
cubren con los vértices nuevos. Esta cuenta incluye soportes vacíos,
puentes y vértices aislados. No se presupone conexión ni planaridad.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Reducción del rango alto al caso seis del Teorema 9.

## Main results

* `support_defect`: Comparación de componentes sobre soportes anidados.
* `rank_slice`: Subgrafo de cualquier rango admisible, con el mismo conjunto de vértices.
-/

@[expose] public section

namespace Multiplicidad.Inferior

open SimpleGraph Multiplicidad.Betti
open scoped Classical

variable {V : Type} [Fintype V] {G H : SimpleGraph V}

theorem support_defect (sub : G ≤ H) :
    Nat.card (H.induce H.support).ConnectedComponent + Nat.card G.support ≤
      Nat.card (G.induce G.support).ConnectedComponent + Nat.card H.support := by
  let φ : G.induce G.support →g H.induce H.support :=
    ⟨fun x => ⟨x.val,support_mono sub x.property⟩,fun h => sub h⟩
  let sender : (G.induce G.support).ConnectedComponent ⊕ ↥(H.support \ G.support) →
      (H.induce H.support).ConnectedComponent :=
    Sum.elim (ConnectedComponent.map φ)
      (fun x => (H.induce H.support).connectedComponentMk ⟨x.val,x.property.1⟩)
  have onto : Function.Surjective sender := by
    intro C
    obtain ⟨x,rfl⟩ := Quot.exists_rep C
    by_cases h : x.val ∈ G.support
    · exact ⟨Sum.inl ((G.induce G.support).connectedComponentMk ⟨x.val,h⟩),rfl⟩
    · exact ⟨Sum.inr ⟨x.val,x.property,h⟩,rfl⟩
  have cmp := Nat.card_le_card_of_surjective sender onto
  rw [Nat.card_sum,Nat.card_coe_set_eq] at cmp
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
  have add := Set.ncard_sdiff_add_ncard_of_subset (support_mono sub)
  omega

theorem rank_loss (sub : G ≤ H) {n : Nat}
    (loss : Nat.card H.edgeSet ≤ Nat.card G.edgeSet + n) :
    betti H ≤ betti G + n := by
  have := support_defect sub
  unfold betti
  omega

theorem rank_slice {b : Nat} (hb : b ≤ betti H) : ∃ K ≤ H, betti K = b := by
  generalize eq : Nat.card H.edgeSet = n
  induction n using Nat.strong_induction_on generalizing H with
  | h n ih =>
    by_cases same : betti H = b
    · exact ⟨H, le_rfl, same⟩
    have ne : 0 < Nat.card H.edgeSet := by have := rank_le_edges H; omega
    obtain ⟨⟨e,he⟩⟩ := (Nat.card_pos_iff.mp ne).1
    let J := H.deleteEdges {e}
    have sub : J ≤ H := H.deleteEdges_le _
    have cnt : Nat.card J.edgeSet + 1 = Nat.card H.edgeSet := by
      rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,show J = H.deleteEdges {e} from rfl,edgeSet_deleteEdges]
      exact Set.ncard_sdiff_singleton_add_one he
    have loss := rank_loss sub cnt.ge
    obtain ⟨K,hK,r⟩ := ih (Nat.card J.edgeSet) (by omega) (H := J) (by omega) rfl
    exact ⟨K, hK.trans sub, r⟩

end Multiplicidad.Inferior
