/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SoportesPares
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.FormulaExtremal

/-!
# Los códigos de longitud mínima admiten un testigo conexo sin puentes

Eliminar una arista puente deja inalterados todos los conjuntos pares de aristas y por ello el rango. El borrado no reduce la cintura y sí disminuye el número de aristas, de modo que ningún testigo mínimo tiene puentes. Se obtiene un testigo conectado y sin puentes para todo b≥1 y toda distancia natural.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Se elimina el puente dentro de la clase de grafos simples y se usa la igualdad del rango sobre el soporte. Esta reducción evita introducir lazos o aristas paralelas.

## Main results

* `bridge_rank`: Invariancia del rango al eliminar un puente
* `minimal_no_bridge`: Ningún minimizador de rango positivo tiene puentes
* `bridgeless_optimum`: Existencia de minimizador conexo sin puentes
-/

@[expose] public section

namespace Multiplicidad.Ciclos

open SimpleGraph Multiplicidad.Betti Multiplicidad.Paridad Multiplicidad.Longitudes
open scoped ENat Classical
noncomputable section

variable {V : Type} [Fintype V] {H : SimpleGraph V} {e : Sym2 V} {b d : Nat}

theorem bridge_rank (bridge : H.IsBridge e) : betti (H.deleteEdges {e}) = betti H := by
  apply rank_by_evens
  ext T
  constructor
  · intro h
    exact ⟨fun i hi => edgeSet_mono (H.deleteEdges_le {e}) (h.1 i hi),h.2⟩
  · intro h
    refine ⟨?_,h.2⟩
    intro i hi
    rw [edgeSet_deleteEdges]
    exact ⟨h.1 i hi,fun m => no_bridge h.1 h.2 ((show i = e from m) ▸ hi) bridge⟩

theorem remove_smaller (he : e ∈ H.edgeSet) :
    Nat.card (H.deleteEdges {e}).edgeSet < Nat.card H.edgeSet := by
  have sub : (H.deleteEdges {e}).edgeFinset ⊂ H.edgeFinset := by
    refine ⟨edgeFinset_mono (H.deleteEdges_le {e}),?_⟩
    intro rev
    have mem := mem_edgeFinset.mp (rev (mem_edgeFinset.mpr he))
    rw [edgeSet_deleteEdges] at mem
    exact mem.2 rfl
  have smaller := Finset.card_lt_card sub
  rwa [edgeFinset_card,edgeFinset_card,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    at smaller

theorem minimal_no_bridge (hb : 0 < b) (rank : betti H = b) (gir : (d : ℕ∞) ≤ H.egirth)
    (size : Nat.card H.edgeSet = L b d) : ∀ i ∈ H.edgeSet, ¬ H.IsBridge i := by
  intro i hi bridge
  have m : Nat.card (H.deleteEdges {i}).edgeSet ∈ Lengths b d :=
    ⟨V,inferInstance,H.deleteEdges {i},(bridge_rank bridge).trans rank,
      gir.trans (egirth_anti (H.deleteEdges_le {i})),rfl⟩
  exact (not_lt_of_ge ((length_minimum hb d).2 m)) ((remove_smaller hi).trans_eq size)

theorem bridgeless_optimum (hb : 0 < b) (d : Nat) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W), G.Connected ∧ betti G = b ∧
      (d : ℕ∞) ≤ G.egirth ∧ Nat.card G.edgeSet = L b d ∧ ∀ i ∈ G.edgeSet, ¬ G.IsBridge i := by
  obtain ⟨W,fin,G,conn,size,gir,edge⟩ := connected_size hb (length_minimum hb d).1
  let _ := conn.nonempty
  have pos := Nat.card_pos (α := W)
  have many : 2 ≤ Nat.card W := by
    by_contra! hsmall
    have le := card_edgeFinset_le_card_choose_two (G := G)
    rw [edgeFinset_card,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,edge,
      show Nat.card W = 1 by omega, show Nat.choose 1 2 = 0 by decide] at le
    omega
  have r : betti G = b := by
    rw [connected_rank conn many,edge]
    omega
  exact ⟨W,fin,G,conn,r,gir,edge,minimal_no_bridge hb r gir edge⟩

end

end Multiplicidad.Ciclos
