/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TraslacionAntipodas

/-!
# Recorrido entre el primer y el último enlace vivo

Para r≥2 los índices de las columnas 1 a r−1 se recorren de
uno en uno en cada sentido. Se ensambla la lista de vértices
de dichos enlaces y se comprueba que las aristas internas y las
transiciones siguen la relación del testigo. Falta aún incorporar
la columna 0 para obtener el recorrido de todos los vértices.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Ensamblaje de las listas centrales con p=0 o p=1.

## Main results

* `index_chain`: Rango, sentido y extremos de la lista de índices.
* `through_blocks`: Cadena de columnas con extremos calculados.
* `center_chain`: Tramo intermedio de cada color en la relación de aristas del testigo.
-/

@[expose] public section

namespace Multiplicidad.Pareja

variable {r p : Nat}

theorem index_chain (hr : 2 ≤ r) (red : Bool) :
    (∀ i ∈ sequenceOf r red, 1 ≤ i ∧ i < r) ∧
    (sequenceOf r red).IsChain (stepIndex red) ∧
    (sequenceOf r red).head? = some (initial r red) ∧
    (sequenceOf r red).getLast? = some (finalIndex r red) := by
  have ne : r-1 ≠ 0 := by omega
  have endEq : r-1-1+1 = r-1 := by omega
  have valid (i : Nat) (h : i ∈ (List.range (r-1)).map Nat.succ) : 1 ≤ i ∧ i < r := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hj
    omega
  cases red
  · refine ⟨valid,?_,?_⟩
    · simp [sequenceOf,List.isChain_map,List.isChain_range,stepIndex]
    · simp [sequenceOf,List.head?_range,List.getLast?_range,ne,initial,finalIndex,endEq]
  · refine ⟨fun i h => valid i (List.mem_reverse.mp h),?_,?_⟩
    · simp [sequenceOf,List.isChain_reverse,List.isChain_map,List.isChain_range,stepIndex]
    · simp [sequenceOf,List.head?_range,List.getLast?_range,ne,initial,finalIndex,endEq]

theorem through_blocks (hp : p ≤ 1) (L : Nat → Nat) (red : Bool)
    (s : List Nat) (hs : ∀ i ∈ s, 1 ≤ i ∧ i < r) (step : s.IsChain (stepIndex red)) :
    let w := s.flatMap (block r L red)
    w.IsChain (Wire r p L) ∧
    w.head? = s.head?.map (fun i => port r L (entry r red i)) ∧
    w.getLast? = s.getLast?.map (fun i => port r L (exitPort r red i)) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    obtain ⟨a,b⟩ := hs i (List.mem_cons_self ..)
    have ch := block_links (hp.trans a) b L red
    have e := entry_site b L red
    have f := exit_site b L red
    cases s with
    | nil => simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.head?_cons,List.getLast?_singleton,Option.map_some] using And.intro ch (And.intro e f)
    | cons j l =>
      obtain ⟨u,v⟩ := List.isChain_cons_cons.mp step
      have valid (k) (hk : k ∈ j :: l) := hs k (List.mem_cons_of_mem _ hk)
      obtain ⟨q,t,w⟩ := ih valid v
      obtain ⟨c,d⟩ := valid j (List.mem_cons_self ..)
      have joined := horizontal L p (beside a b c d u)
      rw [List.head?_cons,Option.map_some] at t
      dsimp only
      rw [List.flatMap_cons]
      refine ⟨ch.append q ?_,?_,?_⟩
      · rw [f,t]
        simpa using joined
      · simp [e]
      · rw [List.getLast?_append,w]
        simp [List.getLast?_cons]

theorem center_chain (hr : 2 ≤ r) (hp : p ≤ 1) (L : Nat → Nat) (red : Bool) :
    (center r L red).IsChain (Wire r p L) ∧
    (center r L red).head? = some (port r L (entry r red (initial r red))) ∧
    (center r L red).getLast? = some (port r L (exitPort r red (finalIndex r red))) := by
  obtain ⟨a,b,c,d⟩ := index_chain hr red
  simpa only [center,c,d,Option.map_some] using through_blocks hp L red _ a b

end Multiplicidad.Pareja
