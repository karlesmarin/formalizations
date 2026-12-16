/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.LongitudPositiva
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AbrirCiclo
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Caso de rango uno de la longitud mínima de códigos gráficos

El grafo ciclo de longitud d≥3 tiene rango uno y cintura al menos d. Se verifica que sus aristas se recorren exactamente una vez y que todo conjunto par no vacío de ellas es el ciclo entero. Así L₁(d)=d y se obtiene directamente el paso p=1 desde d₀=3.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La prueba se realiza para grafos simples de Mathlib sin suponer una representación por núcleos o la determinada para otros rangos.

## Main results

* `round_rank`: Rango uno del grafo ciclo
* `round_girth`: Cintura suficiente de cada testigo
* `one_length`: Mínimo de longitud igual a la distancia
* `one_step`: Traslación de paso y aumento uno desde distancia tres
-/

@[expose] public section

namespace Multiplicidad.Longitudes

open SimpleGraph Multiplicidad.Betti Multiplicidad.Pareja Multiplicidad.Paridad
open scoped ENat Classical

variable {d : Nat}

theorem round_card (n : Nat) : Nat.card (cycleGraph (n+3)).edgeSet = n+3 := by
  have t := (cycleGraph (n+3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le,Finset.sum_const,Finset.card_univ,Nat.card_fin,
    Nat.nsmul_eq_mul,edgeFinset_card,← Nat.card_eq_fintype_card] at t
  omega

theorem round_support (n : Nat) : (cycleGraph (n+3)).support = Set.univ := by
  apply Set.eq_univ_of_forall
  intro i
  by_contra miss
  have t := ((cycleGraph (n+3)).degree_eq_zero_iff_notMem_support i).mpr miss
  rw [cycleGraph_degree_three_le] at t
  contradiction

theorem round_rank (n : Nat) : betti (cycleGraph (n+3)) = 1 := by
  let G := cycleGraph (n+3)
  have size : Nat.card (G.induce G.support).ConnectedComponent = 1 := by
    rw [round_support]
    have h := (induceUnivIso G).connected_iff.mpr connected_cycleGraph_add_one
    let _ := h.preconnected.subsingleton_connectedComponent
    let _ := h.nonempty
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  rw [betti,round_card,size,round_support,Nat.card_univ,Nat.card_fin]
  omega

theorem round_edges (n : Nat) :
    (cycleGraph.cycle n).edges.toFinset = (cycleGraph (n+3)).edgeFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    exact mem_edgeFinset.mpr ((cycleGraph.cycle n).edges_subset_edgeSet (List.mem_toFinset.mp he))
  · have hp := cycleGraph.isCycle_cycle (n := n)
    rw [List.toFinset_card_of_nodup hp.isCircuit.isTrail.edges_nodup,Walk.length_edges,
      cycleGraph.length_cycle,edgeFinset_card,← Nat.card_eq_fintype_card,round_card]

theorem round_girth (n : Nat) :
    (↑(n+3) : ℕ∞) ≤ (cycleGraph (n+3)).egirth := by
  apply (girth_iff _ _).mpr
  intro T sub even nz
  have inside : T ⊆ (cycleGraph.cycle n).edges.toFinset := by
    rw [round_edges]
    exact fun e h => mem_edgeFinset.mpr (sub e h)
  have eq := cycle_even_all (Walk.IsHamiltonianCycle.cycleGraph_cycle n) inside even nz
  rw [eq,round_edges,edgeFinset_card,← Nat.card_eq_fintype_card,round_card]

theorem one_length (hd : 3 ≤ d) : L 1 d = d := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hd
  refine le_antisymm ((length_minimum (b := 1) (by decide) _).2 ?_)
    (elementary_bounds (by decide) hd).1
  exact ⟨Fin (n+3),inferInstance,cycleGraph (n+3),round_rank n,round_girth n,round_card n⟩

theorem one_step (hd : 3 ≤ d) : L 1 (d+1) = L 1 d+1 := by
  rw [one_length hd,one_length (by omega)]

end Multiplicidad.Longitudes
