/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CirculoUnico
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DistanciaCircular

/-!
# Distancias en el ciclo de las diferencias

Cada posición con índice menor que 2r determina una arista variable distinta de todas las demás. Entre dos posiciones hay un recorrido por el arco menor. La longitud se mide en octavos como en las separaciones de puertos. Se requiere haber fijado un ciclo simple de longitud 2r.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La cota de distancias no afirma unicidad de caminos en el grafo ambiente.

## Main results

* `Circle.around`: Recorrido por un arco menor
* `Circle.distinct`: Inyectividad de la numeración de aristas
* `Circle.variable`: Toda posición da una arista de la diferencia simétrica
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Tramos Multiplicidad.Cuota
open scoped ENat Classical

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {p i j : Nat}
variable {D : Duo G p} (C : Circle D)

theorem Circle.go {i : Nat} (hi : i < 2*D.r) :
    C.W.getVert (i+1) = C.atPos (succAt D.r i) := by
  unfold succAt
  split
  · rfl
  · rw [show i+1 = C.W.length by rw [C.span]; omega, Walk.getVert_length]
    exact (C.W.getVert_zero).symm

theorem Circle.next (hi : i < 2*D.r) : D.H.Adj (C.atPos i) (C.atPos (succAt D.r i)) := by
  rw [← C.go hi]
  exact C.W.adj_getVert_succ (by rwa [C.span])

theorem Circle.short (hi : i < 2*D.r) (hj : j < 2*D.r) (ord : i ≤ j) :
    Reach D.H (C.atPos i) (C.atPos j) (8*gap D.r i j) := by
  have simple := reach_between C.W ord
  have start := reach_between C.W (show 0 ≤ i by omega)
  have last := reach_between C.W (show j ≤ C.W.length by rw [C.span]; omega)
  rw [Walk.getVert_zero] at start
  rw [Walk.getVert_length,C.span] at last
  have back := start.symm.trans last.symm
  unfold gap
  by_cases d : j-i ≤ D.r
  · exact simple.grow (by omega)
  exact back.grow (by omega)

theorem Circle.around (hi : i < 2*D.r) (hj : j < 2*D.r) :
    Reach D.H (C.atPos i) (C.atPos j) (8*gap D.r i j) := by
  rcases Nat.le_total i j with le|le
  · exact C.short hi hj le
  have e : gap D.r j i = gap D.r i j := by unfold gap; rw [Nat.add_comm (j-i)]
  rw [← e]
  exact (C.short hj hi le).symm

def Circle.edge (i : Nat) := s(C.atPos i,C.atPos (succAt D.r i))

theorem Circle.distinct (hi : i < 2*D.r) (hj : j < 2*D.r) (eq : C.edge i = C.edge j) :
    i = j := by
  apply trail_index C.cycle.isCircuit.isTrail (show i < C.W.length by rwa [C.span])
    (show j < C.W.length by rwa [C.span])
  rw [stepEdge,stepEdge,C.go hi,C.go hj]
  exact eq

variable [Fintype V]

theorem Circle.variable (hi : i < 2*D.r) : C.edge i ∈ D.delta := by
  rw [← D.edge_delta,mem_edges]
  exact C.next hi

end Multiplicidad.Pareja
