/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.GrafoTheta

/-!
# Recorrido de cada brazo y conexidad de la theta

Desde el primer polo se asciende arista por arista por un brazo de la theta. El recorrido llega a todo vértice, por lo que el grafo inducido en su soporte tiene una sola componente. El recuento incluye el caso de un solo brazo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Se conserva la lista ordenada de aristas de cada recorrido para los circuitos de las caras.

## Main results

* `arm_edges`: Lista de aristas de un brazo completo
* `connected`: Conexidad del grafo
* `one_component`: Número de componentes en el soporte
-/

@[expose] public section

namespace Multiplicidad.Planar.Theta

open SimpleGraph

variable {b d j : Nat} {i a : Fin (b+1)}

def climb (d : Nat) (i : Fin (b+1)) (j : Nat) (h : j ≤ d+2) :
    (net b d).Walk (.inl false) (pin d i j) :=
  match j with
  | 0 => Walk.nil
  | k+1 => (climb d i k (by omega)).concat (beside i h)

def arm (d : Nat) (i : Fin (b+1)) : (net b d).Walk (.inl false) (.inl true) :=
  (climb d i (d+2) le_rfl).copy rfl (last_pin d i)

theorem climb_edges (d : Nat) (i : Fin (b+1)) (j : Nat) (h : j ≤ d+2) :
    (climb d i j h).edges = (List.range j).map (step d i) := by
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [climb,Walk.edges_concat,ih,List.range_succ,List.map_append,List.concat_eq_append]
    rfl

theorem arm_edges (d : Nat) (i : Fin (b+1)) :
    (arm d i).edges = (List.range (d+2)).map (step d i) := by
  rw [arm,Walk.edges_copy,climb_edges]

theorem arm_length (d : Nat) (i : Fin (b+1)) : (arm d i).length = d+2 := by
  rw [← Walk.length_edges,arm_edges,List.length_map,List.length_range]

theorem connected (b d : Nat) : (net b d).Connected := by
  have up (x : Node b d) : (net b d).Reachable (.inl false) x := by
    obtain ⟨i,j,h,rfl⟩ := all_pins x
    exact ⟨climb d i j h⟩
  exact ⟨fun x y => (up x).symm.trans (up y)⟩

theorem one_component (b d : Nat) :
    Nat.card ((net b d).induce (net b d).support).ConnectedComponent = 1 := by
  rw [full_support]
  have h := (induceUnivIso (net b d)).connected_iff.mpr (connected b d)
  let _ := h.preconnected.subsingleton_connectedComponent
  let _ := h.nonempty
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

end Multiplicidad.Planar.Theta
