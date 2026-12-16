/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RestriccionesGrafo

/-!
# Los programas entero y real de un grafo simple

Si el primer Betti del grafo es positivo, el sistema de restricciones de graphCore expresa exactamente las desigualdades de los ciclos del grafo. Con pesos enteros unitarios equivale a exigir la cintura. El mínimo del programa real coincide con el coste métrico del grafo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La igualdad se prueba para cada grafo individual y admite pesos nulos sin hipótesis de planaridad o de conectividad.

## Main results

* `graph_fits`: Equivalencia entre las restricciones enteras y la suma sobre cada ciclo
* `graph_unit`: El vector de unos codifica exactamente la cota de cintura
* `graph_allows`: Equivalencia de factibilidad del programa real y del problema métrico
* `graph_price`: Identidad de los dos mínimos reales
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open SimpleGraph Multiplicidad.Betti
open scoped ENat Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (hb : 0 < betti H)

theorem graph_fits (x : Sym2 V → Nat) (d : Nat) :
    Fits (graphCore H hb) d (fun e => x e.val) ↔
      ∀ u (P : H.Walk u u), P.IsCycle → d ≤ ∑ e ∈ P.edges.toFinset, x e := by
  constructor
  · intro h u P hp
    have low := h _ ((graph_cycles H hb).mpr ⟨u,P,hp,rfl⟩)
    exact low.trans_eq (selected_sum H x
      (fun _ he => P.edges_subset_edgeSet (List.mem_toFinset.mp he)))
  · intro h C hC
    obtain ⟨u,P,hp,rfl⟩ := (graph_cycles H hb).mp hC
    exact (h u P hp).trans_eq (selected_sum H x
      (fun _ he => P.edges_subset_edgeSet (List.mem_toFinset.mp he))).symm

theorem graph_unit (d : Nat) :
    Fits (graphCore H hb) d (fun _ => 1) ↔ (d : ℕ∞) ≤ H.egirth := by
  rw [le_egirth]
  constructor
  · intro h u P hp
    have low := h _ ((graph_cycles H hb).mpr ⟨u,P,hp,rfl⟩)
    rw [Finset.sum_const,smul_eq_mul,mul_one,cycle_count H hp] at low
    exact ENat.natCast_le_natCast.mpr low
  · intro h C hC
    obtain ⟨u,P,hp,rfl⟩ := (graph_cycles H hb).mp hC
    rw [Finset.sum_const,smul_eq_mul,mul_one,cycle_count H hp]
    exact ENat.natCast_le_natCast.mp (h u P hp)

theorem graph_allows (x : Sym2 V → ℝ) :
    Allows (graphCore H hb) (fun e => x e.val) ↔ Planar.Feasible H 1 x := by
  constructor
  · intro h
    refine ⟨fun e he => h.1 ⟨e,he⟩,?_⟩
    intro u P hp
    have low := h.2 _ ((graph_cycles H hb).mpr ⟨u,P,hp,rfl⟩)
    exact low.trans_eq (selected_sum H x
      (fun _ he => P.edges_subset_edgeSet (List.mem_toFinset.mp he)))
  · intro h
    refine ⟨fun e => h.1 _ e.property,?_⟩
    intro C hC
    obtain ⟨u,P,hp,rfl⟩ := (graph_cycles H hb).mp hC
    exact (h.2 u P hp).trans_eq (selected_sum H x
      (fun _ he => P.edges_subset_edgeSet (List.mem_toFinset.mp he))).symm

theorem graph_price : price (graphCore H hb) = Planar.cost H := by
  apply le_antisymm
  · obtain ⟨w,ok,size⟩ := (Planar.cost_minimum H).1
    have le := (real_minimum (graphCore H hb)).2 _ ((graph_allows H hb w).mpr ok)
    exact le.trans_eq ((full_cost H w).trans size.symm)
  obtain ⟨x,hx,eq⟩ := (real_minimum (graphCore H hb)).1
  let w (e : Sym2 V) := if h : e ∈ H.edgeSet then x ⟨e,h⟩ else 0
  have ext : (fun e : H.edgeSet => w e.val) = x := by
    funext e
    simp [w,e.property]
  have ok := (graph_allows H hb w).mp (by rw [ext]; exact hx.1)
  have size := full_cost H w
  rw [ext,eq] at size
  exact (Planar.cost_minimum H).2 ⟨w,ok,size⟩

end

end Multiplicidad.Nucleos
