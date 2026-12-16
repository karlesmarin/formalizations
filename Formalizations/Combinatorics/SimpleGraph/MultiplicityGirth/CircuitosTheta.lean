/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RecorridoTheta
public import Mathlib.Data.List.Nodup

/-!
# Circuitos de dos brazos de una theta

La ida por un brazo y la vuelta por otro diferente constituyen un circuito de longitud 2(d+2) en la theta subdividida. Se comprueba que las listas de aristas de ambos brazos son disjuntas y sin repeticiones.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La noción IsCircuit basta para el dato facial. La evaluación exacta de la cintura se realizará con una cota para todo ciclo.

## Main results

* `arm_disjoint`: Disjunción de aristas entre brazos distintos
* `rim_length`: Longitud de los recorridos de ida y vuelta
* `circuit`: Circuito no vacío para cualquier par de brazos distintos
-/

@[expose] public section

namespace Multiplicidad.Planar.Theta

open SimpleGraph

variable {b d j : Nat} {i a : Fin (b+1)}

theorem arm_mem {e : Sym2 (Node b d)} :
    e ∈ (arm d i).edges ↔ ∃ j, j < d+2 ∧ step d i j = e := by
  simp [arm_edges]

theorem arm_nodup (d : Nat) (i : Fin (b+1)) : (arm d i).edges.Nodup := by
  rw [arm_edges]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro j hj k hk eq
  exact (step_eq (List.mem_range.mp hj) (List.mem_range.mp hk) eq).2

theorem arm_disjoint (d : Nat) (ne : i ≠ a) :
    List.Disjoint (arm d i).edges (arm d a).edges := by
  intro e h k
  obtain ⟨j,hj,rfl⟩ := arm_mem.mp h
  obtain ⟨l,hl,t⟩ := arm_mem.mp k
  exact ne (step_eq hj hl t.symm).1

def rim (d : Nat) (i a : Fin (b+1)) : (net b d).Walk (.inl false) (.inl false) :=
  (arm d i).append (arm d a).reverse

theorem rim_mem {e : Sym2 (Node b d)} :
    e ∈ (rim d i a).edges ↔ e ∈ (arm d i).edges ∨ e ∈ (arm d a).edges := by
  simp [rim]

theorem rim_length (d : Nat) (i a : Fin (b+1)) : (rim d i a).length = 2*(d+2) := by
  rw [rim,Walk.length_append,Walk.length_reverse,arm_length,arm_length,two_mul]

theorem circuit (d : Nat) (ne : i ≠ a) : (rim d i a).IsCircuit := by
  refine ⟨⟨?_⟩,?_⟩
  · rw [rim,Walk.edges_append,Walk.edges_reverse]
    refine (arm_nodup d i).append (List.nodup_reverse.mpr (arm_nodup d a)) ?_
    intro e h k
    exact arm_disjoint d ne h (List.mem_reverse.mp k)
  · intro h
    have t := rim_length d i a
    rw [h,Walk.length_nil] at t
    omega

end Multiplicidad.Planar.Theta
