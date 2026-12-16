/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RecorteSistole
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Vértices de ramificación y extremos de cadenas en rango b

En un grafo simple finito conexo de primer Betti b≥1 sin puentes, todo vértice tiene grado al menos dos. La suma de los grados de los vértices de grado al menos tres es 2b−2 más dos veces su número. Hay a lo sumo 2b−2 de esos vértices y 2(3b−3) incidencias en ellos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La cuenta trata incidencias, por lo que las dos llegadas de una cadena a un mismo vértice se cuentan dos veces. Para b=1 el conjunto de vértices de ramificación es vacío.

## Main results

* `min_degree`: Todo vértice tiene al menos dos vecinos
* `branch_identity`: Identidad de incidencias tras separar los vértices de grado dos
* `branch_limits`: Límites de vértices de ramificación y extremos de cadenas
-/

@[expose] public section

namespace Multiplicidad.Ciclos

open SimpleGraph Multiplicidad.Betti Multiplicidad.Longitudes
open scoped ENat Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}

def branches (G : SimpleGraph V) : Finset V := Finset.univ.filter (fun v => 3 ≤ G.degree v)

omit [Fintype V] in
theorem second_neighbor {u v : V} (a : G.Adj u v) (free : ¬ G.IsBridge s(u,v)) :
    ∃ z, G.Adj u z ∧ z ≠ v := by
  rw [isBridge_iff,not_not] at free
  obtain ⟨P⟩ := free
  have h := deleteEdges_adj.mp (P.adj_snd (P.not_nil_of_ne a.ne))
  refine ⟨P.snd,h.1,?_⟩
  intro eq
  apply h.2
  rw [eq]
  rfl

theorem min_degree (conn : G.Connected) (pos : 0 < betti G)
    (free : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (u : V) : 2 ≤ G.degree u := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]
    exact Sistole.enough_vertices pos)
  obtain ⟨v,a⟩ := conn.preconnected.exists_adj_of_nontrivial u
  obtain ⟨z,hz,ne⟩ := second_neighbor a (free _ a)
  have incl : ({z,v} : Finset V) ⊆ G.neighborFinset u := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact (G.mem_neighborFinset u _).mpr hz
    · rw [Finset.mem_singleton.mp hw]
      exact (G.mem_neighborFinset u _).mpr a
  exact (Finset.card_pair ne).symm.le.trans (Finset.card_le_card incl)

theorem branch_identity (conn : G.Connected) (pos : 0 < betti G)
    (free : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    (∑ u ∈ branches G, G.degree u) + 2 = 2*betti G + 2*(branches G).card := by
  let low := Finset.univ.filter (fun u => ¬3 ≤ G.degree u)
  have each (u : V) (hu : u ∈ low) : G.degree u = 2 := by
    have := min_degree conn pos free u
    have := (Finset.mem_filter.mp hu).2
    omega
  have size : (branches G).card + low.card = Nat.card V := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not ..
  have eq : (∑ u ∈ branches G, G.degree u) + (∑ u ∈ low, G.degree u) =
      2 * Nat.card G.edgeSet := by
    unfold branches low
    rw [Finset.sum_filter_add_sum_filter_not,G.sum_degrees_eq_twice_card_edges,
      edgeFinset_card, ← Nat.card_eq_fintype_card]
  rw [Finset.sum_congr (s₁ := low) rfl each,Finset.sum_const,smul_eq_mul] at eq
  have r := connected_rank conn (Sistole.enough_vertices pos)
  omega

theorem branch_limits (conn : G.Connected) (pos : 0 < betti G)
    (free : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    (branches G).card ≤ 2*betti G-2 ∧
      (∑ u ∈ branches G, G.degree u) ≤ 2*(3*betti G-3) := by
  have sum := branch_identity conn pos free
  have low : (∑ _u ∈ branches G, (3 : Nat)) ≤ ∑ u ∈ branches G, G.degree u :=
    Finset.sum_le_sum (fun _ hu => (Finset.mem_filter.mp hu).2)
  rw [Finset.sum_const,smul_eq_mul] at low
  omega

end

end Multiplicidad.Ciclos
