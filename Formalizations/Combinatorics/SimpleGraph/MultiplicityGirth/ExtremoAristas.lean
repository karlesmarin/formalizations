/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.LongitudesSimples
public import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# El máximo de aristas con cintura prescrita se alcanza en un grafo conexo

Se formaliza ex_d(v) como el máximo de aristas en grafos simples sobre v vértices con cintura al menos d. Se obtiene un testigo para todo v y se prueba su conexidad cuando v≥1, pues agregar un puente entre dos componentes no crea ciclos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La definición permite cualquier tipo finito de vértices de cardinal v y la cintura infinita de los bosques.

## Main results

* `extreme_size`: Existencia del máximo de aristas
* `join_bridge`: La adición de un puente conserva toda cota inferior de cintura
* `extreme_witness`: Existencia de un testigo conexo por cada orden positivo
-/

@[expose] public section

namespace Multiplicidad.Longitudes

open SimpleGraph
open scoped ENat Classical

variable {V : Type} {G : SimpleGraph V} {d v m : Nat}

def edgeCounts (d v : Nat) : Set Nat := { m | ∃ (V : Type) (_ : Fintype V)
    (H : SimpleGraph V), Nat.card V = v ∧ (d : ℕ∞) ≤ H.egirth ∧ Nat.card H.edgeSet = m }

noncomputable def extremal (d v : Nat) : Nat := sSup (edgeCounts d v)

theorem extreme_size (d v : Nat) : IsGreatest (edgeCounts d v) (extremal d v) := by
  have bound : BddAbove (edgeCounts d v) := by
    refine ⟨v.choose 2,?_⟩
    rintro m ⟨W,fin,H,size,_,rfl⟩
    have low := card_edgeFinset_le_card_choose_two (G := H)
    rw [edgeFinset_card,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,size] at low
    exact low
  have nz : (edgeCounts d v).Nonempty :=
    ⟨_,Fin v,inferInstance,⊥,Nat.card_fin _,by simp,rfl⟩
  exact ⟨Nat.sSup_mem nz bound,fun _ h => le_csSup bound h⟩

theorem join_bridge {x y : V} (ne : ¬G.Reachable x y) (gir : (d : ℕ∞) ≤ G.egirth) :
    (d : ℕ∞) ≤ (G ⊔ edge x y).egirth := by
  have dist : x ≠ y := by rintro rfl; exact ne Reachable.rfl
  have bridge : (G ⊔ edge x y).IsBridge s(x,y) :=
    isBridge_sup_edge.mpr (IsBridge.of_not_reachable ne)
  apply le_egirth.mpr
  intro u P hp
  have sub : ∀ e, e ∈ P.edges → e ∈ G.edgeSet := by
    intro e he
    have m := P.edges_subset_edgeSet he
    rw [edgeSet_sup,edgeSet_edge_of_ne dist] at m
    rcases m with l|l
    · exact l
    have eq : e = s(x,y) := l
    exact False.elim (bridge.notMem_edges_of_isCycle hp (eq ▸ he))
  have ok : (P.transfer G sub).IsCycle := by simpa only [Walk.isCycle_transfer] using hp
  simpa only [Walk.length_transfer] using le_egirth.mp gir u _ ok

theorem extreme_connected [Fintype V] (size : Nat.card V = v) (hv : 0 < v)
    (gir : (d : ℕ∞) ≤ G.egirth) (top : Nat.card G.edgeSet = extremal d v) :
    G.Connected := by
  have ne : Nonempty V := Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card,size]; exact hv)
  refine ⟨?_⟩
  intro x y
  by_contra miss
  have dist : x ≠ y := by rintro rfl; exact miss Reachable.rfl
  have n : ¬G.Adj x y := fun h => miss h.reachable
  have eq := G.card_edgeFinset_sup_edge n dist
  rw [edgeFinset_card,edgeFinset_card,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,top] at eq
  have high := (extreme_size d v).2 ⟨V,inferInstance,G ⊔ edge x y,size,join_bridge miss gir,eq⟩
  omega

theorem extreme_witness (d : Nat) (hv : 0 < v) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), Nat.card W = v ∧ H.Connected ∧
      (d : ℕ∞) ≤ H.egirth ∧ Nat.card H.edgeSet = extremal d v := by
  obtain ⟨W,fin,H,size,gir,top⟩ := (extreme_size d v).1
  exact ⟨W,fin,H,size,extreme_connected size hv gir top,gir,top⟩

end Multiplicidad.Longitudes
