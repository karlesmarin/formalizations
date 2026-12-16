/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ExtremoAristas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.LongitudPositiva

/-!
# Recortar un grafo conexo al rango exacto manteniendo la cintura

Si un grafo simple finito conexo de orden v tiene al menos v+b−1 aristas y cintura al menos d, con b≥1, se obtiene un testigo de L_b(d) con v+b−1 aristas. Se conservan las aristas de un árbol generador y se añaden b aristas del grafo original.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. El rango se mide sobre el soporte. Se excluye el caso de un solo vértice usando la simplicidad y el presupuesto positivo de aristas.

## Main results

* `retain_edges`: Subgrafo de tamaño exacto que retiene el árbol
* `connected_rank`: Rango de un grafo conexo no trivial
* `span_plus`: Testigo de rango exacto y cintura prescrita
-/

@[expose] public section

namespace Multiplicidad.Longitudes

open SimpleGraph Multiplicidad.Betti
open scoped ENat Classical

variable {V : Type} [Fintype V] {T G : SimpleGraph V} {d b m : Nat}

theorem retain_edges (sub : T ≤ G) (lo : Nat.card T.edgeSet ≤ m) (hi : m ≤ Nat.card G.edgeSet) :
    ∃ J : SimpleGraph V, T ≤ J ∧ J ≤ G ∧ Nat.card J.edgeSet = m := by
  have a : T.edgeFinset.card ≤ m := by rwa [edgeFinset_card, ← Nat.card_eq_fintype_card]
  have z : m ≤ G.edgeFinset.card := by rwa [edgeFinset_card, ← Nat.card_eq_fintype_card]
  obtain ⟨S,le,ge,size⟩ := Finset.exists_subsuperset_card_eq (edgeFinset_mono sub) a z
  let J := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  have inG : ∀ e ∈ S, e ∈ G.edgeSet := fun _ h => mem_edgeFinset.mp (ge h)
  have eq : J.edgeSet = ↑S := by
    ext e
    unfold J
    rw [edgeSet_fromEdgeSet]
    exact ⟨fun h => h.1,fun h => ⟨h,G.not_isDiag_of_mem_edgeSet (inG e h)⟩⟩
  refine ⟨J,?_,?_,?_⟩
  · intro x y h
    change s(x,y) ∈ J.edgeSet
    rw [eq]
    exact le (mem_edgeFinset.mpr h)
  · exact fun _ _ h => inG _ h.1
  · rw [eq]
    change Nat.card S = m
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,size]

theorem connected_rank (conn : G.Connected) (ne : 2 ≤ Nat.card V) :
    betti G = Nat.card G.edgeSet + 1 - Nat.card V := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]
    exact ne)
  have one : Nat.card (G.induce Set.univ).ConnectedComponent = 1 := by
    have h := (induceUnivIso G).connected_iff.mpr conn
    let _ := h.preconnected.subsingleton_connectedComponent
    let _ := h.nonempty
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  rw [betti,conn.preconnected.support_eq_univ,one,Nat.card_eq_fintype_card (α := Set.univ),
    Fintype.card_setUniv,Nat.card_eq_fintype_card (α := V)]

theorem span_plus (conn : G.Connected) (gir : (d : ℕ∞) ≤ G.egirth)
    (e : Nat.card V + b - 1 ≤ Nat.card G.edgeSet) (hb : 0 < b) :
    Nat.card V + b - 1 ∈ Lengths b d := by
  obtain ⟨T, le, tree⟩ := conn.exists_isTree_le
  have dim := (isTree_iff_connected_and_card.mp tree).2
  have big : 2 ≤ Nat.card V := by
    by_contra! h
    have zero := card_edgeFinset_le_card_choose_two (G := G)
    rw [edgeFinset_card,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
      show Nat.card V = 1 by omega, show Nat.choose 1 2 = 0 by decide] at zero
    omega
  obtain ⟨J,low,sub,size⟩ := retain_edges le (by omega) e
  refine ⟨V,inferInstance,J,?_,gir.trans (egirth_anti sub),size⟩
  rw [connected_rank (tree.connected.mono low) big,size]
  omega

end Multiplicidad.Longitudes
