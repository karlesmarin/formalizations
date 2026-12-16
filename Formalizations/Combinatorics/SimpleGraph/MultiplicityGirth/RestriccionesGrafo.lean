/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.NucleoReal
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.MedidaSistolica

/-!
# Los ciclos simples de un grafo como restricciones finitas

A cada grafo simple finito de primer Betti positivo se asocia una familia finita no vacía de conjuntos de aristas que son exactamente los soportes de sus ciclos simples. Se comprueba que cada soporte conserva su cardinal y todas las sumas de pesos al cambiar entre aristas presentes y pares de vértices.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Este paso traduce el propio grafo al lenguaje de programas de núcleos. Todavía no suprime puentes ni cadenas de grado dos, y no produce una familia finita común para cada rango.

## Main results

* `selected_sum`: La suma de pesos sobre las aristas de un ciclo coincide en las dos representaciones
* `cycle_count`: El soporte tiene el tamaño exacto de la longitud del ciclo
* `graph_cycles`: El programa de restricciones contiene exactamente los soportes de ciclos simples
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open SimpleGraph Multiplicidad.Betti
open scoped ENat Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)

def selectEdges (T : Finset (Sym2 V)) : Finset H.edgeSet :=
  Finset.univ.filter (fun e => e.val ∈ T)

theorem selected_image {T : Finset (Sym2 V)} (sub : ∀ e ∈ T, e ∈ H.edgeSet) :
    (selectEdges H T).image Subtype.val = T := by
  ext e
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hi).2
  · intro h
    exact Finset.mem_image.mpr ⟨⟨e,sub e h⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem selected_sum {R : Type} [AddCommMonoid R] (w : Sym2 V → R)
    {T : Finset (Sym2 V)} (sub : ∀ e ∈ T, e ∈ H.edgeSet) :
    (∑ e ∈ selectEdges H T, w e.val) = ∑ e ∈ T, w e := by
  have eq := congrArg (fun S : Finset (Sym2 V) => ∑ e ∈ S, w e) (selected_image H sub)
  simpa only [Finset.sum_image Subtype.val_injective.injOn] using eq

theorem full_cost {R : Type} [AddCommMonoid R] (w : Sym2 V → R) :
    cost (fun e : H.edgeSet => w e.val) = ∑ e ∈ H.edgeFinset, w e := by
  have eq : selectEdges H H.edgeFinset = Finset.univ := by
    ext e
    simp [selectEdges]
  have h := selected_sum H w (T := H.edgeFinset) (fun _ z => mem_edgeFinset.mp z)
  rwa [eq] at h

theorem cycle_count {u : V} {P : H.Walk u u} (hp : P.IsCycle) :
    (selectEdges H P.edges.toFinset).card = P.length := by
  have eq := selected_image H (T := P.edges.toFinset)
    (fun _ h => P.edges_subset_edgeSet (List.mem_toFinset.mp h))
  rw [← Finset.card_image_of_injective _ Subtype.val_injective,eq,
    List.toFinset_card_of_nodup hp.isCircuit.isTrail.edges_nodup,Walk.length_edges]

def graphCore (hb : 0 < betti H) : Core H.edgeSet where
  cycles := Finset.univ.filter fun C =>
    ∃ (u : V) (P : H.Walk u u), P.IsCycle ∧ C = selectEdges H P.edges.toFinset
  cyclic := by
    obtain ⟨u,P,hp⟩ := Sistole.has_cycle hb
    exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,P,hp,rfl⟩⟩
  proper := by
    intro C hC
    obtain ⟨u,P,hp,rfl⟩ := (Finset.mem_filter.mp hC).2
    rw [← Finset.card_pos,cycle_count H hp]
    exact lt_of_lt_of_le (by decide : 0 < 3) hp.isCircuit.three_le_length

theorem graph_cycles (hb : 0 < betti H) {C : Finset H.edgeSet} :
    C ∈ (graphCore H hb).cycles ↔
      ∃ (u : V) (P : H.Walk u u), P.IsCycle ∧ C = selectEdges H P.edges.toFinset :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

end

end Multiplicidad.Nucleos
