/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DatosPareja
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.GrafoDensoPareja
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CuotaPar

/-!
# Diferencia simétrica, dos colores y cierre de la rama densa

Para una pareja de caminos o ciclos en un grafo simple finito,
cada color tiene r aristas y su diferencia simétrica es un conjunto
par no vacío de tamaño 2r. Si la cintura es al menos g, r alcanza
al menos el semientero superior h. La unión contiene n+r−p aristas.
Para n+2p≤2r esto da la cota inferior de orden del teorema, incluso
antes de recortar extremos comunes.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Primer caso completo de la cota inferior conectado con los datos de las dos filas.

## Main results

* `Duo.even`: La diferencia simétrica es par por igualdad de cuotas.
* `Duo.radius`: Cada color contiene al menos h aristas.
* `Duo.dense`: La condición n+2p≤2r basta para la cota inferior de orden.
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Cuota Multiplicidad.Paridad Multiplicidad.Saturacion
open scoped ENat symmDiff

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {p g : Nat} (D : Duo G p)

def Duo.r := (D.left \ D.right).card

def Duo.delta := D.left ∆ D.right

def Duo.H := fromEdgeSet (D.delta : Set (Sym2 V))

include D in
theorem Duo.mode : p=0 ∨ p=1 := by
  rcases D.blue with h|h
  · exact Or.inr h.1
  · exact Or.inl h.1

theorem Duo.inside : ∀ e ∈ D.delta, e ∈ G.edgeSet := by
  intro e he
  rcases Finset.mem_symmDiff.mp he with h|h
  · exact D.blue.included e h.1
  · exact D.red.included e h.1

theorem Duo.sub : D.H ≤ G := fun _ _ h => D.inside _ h.1

theorem Duo.even : EvenEdges D.delta := by
  intro x
  rw [Duo.delta,pulse_add,pulse_hits,pulse_hits,D.same x,ZModModule.add_self]

variable [Fintype V]

theorem Duo.edge_delta : edges D.H = D.delta := by
  ext e
  rw [mem_edges,Duo.H,edgeSet_fromEdgeSet]
  exact ⟨fun h => h.1,fun h => ⟨h,G.not_isDiag_of_mem_edgeSet (D.inside _ h)⟩⟩

theorem Duo.balanced : (D.right \ D.left).card = D.r := by
  have a := Finset.card_sdiff_add_card_inter D.left D.right
  have b := Finset.card_sdiff_add_card_inter D.right D.left
  rw [Finset.inter_comm] at b
  have c := D.blue.length
  have d := D.red.length
  unfold Duo.r
  omega

theorem Duo.delta_size : D.delta.card = 2*D.r := by
  have dis : Disjoint (D.left \ D.right) (D.right \ D.left) := by
    simp only [Finset.disjoint_left,Finset.mem_sdiff]
    tauto
  rw [Duo.delta,Finset.symmDiff_def,Finset.card_union_of_disjoint dis,D.balanced]
  unfold Duo.r
  omega

theorem Duo.changed : (D.left \ D.right).Nonempty := by
  by_contra miss
  have z : D.r = 0 := by
    unfold Duo.r
    exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp miss)
  have a : D.left \ D.right = ∅ := Finset.card_eq_zero.mp z
  have b : D.right \ D.left = ∅ := Finset.card_eq_zero.mp (D.balanced.trans z)
  exact D.different (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp a)
    (Finset.sdiff_eq_empty_iff_subset.mp b))

theorem Duo.radius (gir : (g : ℕ∞) ≤ G.egirth) : half g ≤ D.r := by
  obtain ⟨e,he⟩ := D.changed
  have hit : e ∈ D.delta := Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp he))
  have a := (girth_iff _ _).mp gir D.delta D.inside D.even ⟨e,hit⟩
  rw [D.delta_size] at a
  unfold half
  omega

theorem Duo.union_lower : Nat.card V + D.r ≤ Nat.card G.edgeSet + p := by
  have incl : D.right ∪ (D.left \ D.right) ⊆ edges G := by
    intro e he
    rw [mem_edges]
    rcases Finset.mem_union.mp he with h|h
    · exact D.red.included _ h
    · exact D.blue.included _ (Finset.mem_sdiff.mp h).1
  have dis : Disjoint D.right (D.left \ D.right) :=
    Finset.disjoint_left.mpr (fun _ he h => (Finset.mem_sdiff.mp h).2 he)
  have h := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint dis,size] at h
  have := D.red.length
  unfold Duo.r
  omega

theorem Duo.dense (hg : 3 ≤ g) (gir : (g : ℕ∞) ≤ G.egirth)
    (big : Nat.card V + 2*p ≤ 2*D.r) : value g p ≤ Nat.card V := by
  have a := D.union_lower
  have c := D.blue.length
  have d : 0 < D.r := Finset.card_pos.mpr D.changed
  have b : D.r ≤ D.left.card := Finset.card_le_card Finset.sdiff_subset
  have e := D.mode
  exact dense_graph G hg (by omega) (by omega) gir (by omega)

end Multiplicidad.Pareja
