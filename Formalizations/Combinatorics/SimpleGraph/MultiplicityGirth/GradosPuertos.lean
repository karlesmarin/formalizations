/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EmparejarColores
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ProyectarPuertos

/-!
# Cada puerto activo tiene grado dos y el grafo no tiene puentes

Para una pareja de caminos o ciclos hamiltonianos se calculan
las incidencias del grafo de puertos. El puerto inicial queda
activo en cada vértice del soporte de la diferencia simétrica y el
segundo en cada vértice de grado cuatro. El grafo K tiene 2r aristas,
ningún puente y cintura al menos la exigida al grafo original. Se
permiten vértices aislados y componentes distintas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Comprobación de las hipótesis de la fórmula de área para el grafo desdoblado.

## Main results

* `Duo.port_regular`: Cada puerto tiene grado cero o dos.
* `Duo.K_bridgeless`: El grafo de puertos no tiene puentes.
* `Duo.K_size`: Se conservan las 2r aristas variables.
* `Duo.K_girth`: Se conserva la cota de cintura.
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Cuota Multiplicidad.Puertos Multiplicidad.Tramos
open Multiplicidad.Paridad Multiplicidad.Saturacion
open scoped ENat Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {p g : Nat}
variable (D : Duo G p)

theorem Duo.port_equations {x : V} (hx : x ∈ D.H.support) :
    hits (edges D.K) (x,false) = 2 ∧ hits (edges D.K) (x,true)+2 = hits D.delta x := by
  obtain ⟨sub,card,_⟩ := D.paired_spec hx
  have a : (Cuota.star D.delta x).filter (fun e => D.tag x e = false) = D.paired x := by
    ext e
    simp only [Duo.tag,Finset.mem_filter,decide_eq_false_iff_not,not_not]
    exact and_iff_right_of_imp (fun h => sub h)
  have b : (Cuota.star D.delta x).filter (fun e => D.tag x e = true) =
      Cuota.star D.delta x \ D.paired x := by
    ext e
    simp [Duo.tag]
  rw [Duo.K,port_count,port_count,D.edge_delta,a,b,Finset.card_sdiff_of_subset sub,card]
  have low := Finset.card_le_card sub
  unfold hits
  omega

theorem Duo.port_regular (u : V × Bool) :
    hits (edges D.K) u = 0 ∨ hits (edges D.K) u = 2 := by
  rcases u with ⟨x,b⟩
  by_cases h : x ∈ D.H.support
  · have a := D.port_equations h
    have d := (D.at_port h).1
    cases b <;> omega
  · left
    rw [Duo.K,port_count,D.edge_delta]
    have eq : hits D.delta x = 0 := by
      rw [D.delta_hits]
      exact (D.H.degree_eq_zero_iff_notMem_support x).mpr h
    exact Nat.eq_zero_of_le_zero ((Finset.card_filter_le _ _).trans eq.le)

theorem Duo.K_bridgeless : Bridgeless D.K := by
  have even : EvenEdges (edges D.K) := by
    intro x
    rw [pulse_hits]
    rcases D.port_regular x with d|d
    · simp [d]
    rw [d]
    decide
  exact fun _ h => no_bridge (fun _ he => mem_edges.mp he) even (mem_edges.mpr h)

theorem Duo.left_live {x : V} (h : x ∈ D.H.support) : (x,false) ∈ D.K.support := by
  apply (port_support D.H D.tag x false).mpr
  rw [← show D.K = splitGraph D.H D.tag from rfl,(D.port_equations h).1]
  decide

theorem Duo.right_live {x : V} (h : x ∈ D.H.support) (d : hits D.delta x = 4) :
    (x,true) ∈ D.K.support := by
  apply (port_support D.H D.tag x true).mpr
  change 0 < hits (edges D.K) (x,true)
  have := (D.port_equations h).2
  omega

theorem Duo.K_size : Nat.card D.K.edgeSet = 2*D.r := by
  rw [Duo.K,split_size,← size,D.edge_delta,D.delta_size]

theorem Duo.K_girth (gir : (g : ℕ∞) ≤ G.egirth) : (g : ℕ∞) ≤ D.K.egirth :=
  split_girth D.tag (gir.trans (egirth_anti D.sub))

end

end Multiplicidad.Pareja
