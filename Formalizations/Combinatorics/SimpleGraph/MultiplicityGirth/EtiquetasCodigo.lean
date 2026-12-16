/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.LecturaSimple
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RestriccionesGrafo

/-!
# Lectura de los pesos de un grafo simple como distancia de código

Se fijan dos extremos por cada arista de un grafo simple finito. Si los pesos enteros no negativos satisfacen la cota d en cada ciclo, toda palabra binaria no nula del sistema de incidencia tiene peso al menos d. Se obtiene el cardinal exacto 2^b y se mantiene el coste total.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La elección de orden de los extremos es irrelevante sobre el cuerpo binario. Se admiten pesos cero y grafos inconexos, con primer Betti positivo para definir su programa de ciclos.

## Main results

* `listed_read`: Recuperación exacta del grafo inicial
* `listed_distance`: Todo soporte binario no vacío contiene un ciclo y pesa al menos d
* `listed_realizes`: Rango, coste y distancia del sistema etiquetado inicial
-/

@[expose] public section

namespace Multiplicidad.Subdivision

open Multiplicidad.Betti Multiplicidad.Ciclos Multiplicidad.Paridad Multiplicidad.Nucleos
open scoped ENat Classical
noncomputable section

variable {V : Type} (H : SimpleGraph V)

def listed : Multi V H.edgeSet :=
  ⟨fun e => e.val.out.1,fun e => e.val.out.2⟩

theorem listed_edge (e : H.edgeSet) : edge (listed H) e = e.val :=
  Sym2.mk_fst_out_snd_out e.val

theorem listed_simple : Simple (listed H) := by
  constructor
  · intro e eq
    have diag : (edge (listed H) e).IsDiag := Sym2.mk_isDiag_iff.mpr eq
    rw [listed_edge] at diag
    exact H.not_isDiag_of_mem_edgeSet e.property diag
  intro e f eq
  rw [listed_edge,listed_edge] at eq
  exact Subtype.ext eq

theorem listed_read : readGraph (listed H) = H := by
  apply SimpleGraph.edgeSet_injective
  rw [read_edges (listed_simple H)]
  ext a
  constructor
  · rintro ⟨e,rfl⟩
    rw [listed_edge]
    exact e.property
  · intro h
    exact ⟨⟨a,h⟩,listed_edge H _⟩

variable [Fintype V] [DecidableEq V]

theorem listed_labels (x : H.edgeSet → ZMod 2) : labels (listed H) x = marks x := by
  have eq : edge (listed H) = Subtype.val := funext (listed_edge H)
  rw [labels,eq]
  rfl

theorem listed_distance (hb : 0 < betti H) {d : Nat} {w : H.edgeSet → Nat}
    (hw : Fits (graphCore H hb) d w) : Distance (listed H) d w := by
  intro x hx ne
  have even := (valid_iff_even (listed_simple H) x).mp hx
  rw [listed_labels] at even
  have nz : (marks x).Nonempty := Finset.card_pos.mp (by
    rw [marks_card]
    exact hammingNorm_pos_iff.mpr ne)
  obtain ⟨e,he⟩ := nz
  obtain ⟨u,P,hp,_,sub⟩ := cycle_inside (marks_sub x) even he
  have le : SimpleGraph.fromEdgeSet (marks x : Set (Sym2 V)) ≤ H :=
    fun _ _ h => marks_sub x _ h.1
  have low := hw _ ((graph_cycles H hb).mpr ⟨u,P.mapLe le,hp.mapLe le,rfl⟩)
  rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at low
  refine low.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _))
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_marks x i).mp
    (sub (Finset.mem_filter.mp hi).2)⟩

theorem listed_realizes (hb : 0 < betti H) {d : Nat} {w : H.edgeSet → Nat}
    (hw : Fits (graphCore H hb) d w) :
    Realizes (listed H) (betti H) d (cost w) w := by
  refine ⟨?_, listed_distance H hb hw,rfl⟩
  rw [read_count (listed_simple H),listed_read]

end

end Multiplicidad.Subdivision
