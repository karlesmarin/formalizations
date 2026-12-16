/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ComprobarCircuitos

/-!
# Cada arista se usa a lo sumo q veces

La ocupación de una capa de bits suma la posición pedida si queda sitio y propaga su coincidencia a la capa siguiente. Se comprueba que la asignación booleana preserva el número de capas y suma exactamente una ocurrencia por arista del recorrido. La capacidad resultante es independiente de la validez geométrica de los recorridos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Paso de recuento en la cobertura cúbica, válido con repeticiones de palabras.

## Main results

* `occupy_count`: La ocupación aceptada incrementa el contador correcto.
* `allocate_bound`: Las capas limitan el número de usos de cada índice.
-/

@[expose] public section

namespace Multiplicidad.TablaCubica

def unitAt (i x : Nat) : Nat := if x.testBit i then 1 else 0

def uses (i : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => unitAt i a + uses i as

theorem occupy_size (x : Nat) (bs : List Nat) : (occupy x bs).length = bs.length := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih => simp [occupy,ih]

theorem occupy_count (i x : Nat) (bs : List Nat) (ok : room x bs = true) :
    uses i (occupy x bs) = unitAt i x + uses i bs := by
  induction bs generalizing x with
  | nil =>
    simp [room] at ok
    simp [ok,occupy,unitAt,uses]
  | cons b bs ih =>
    rw [room] at ok
    rw [occupy,uses,ih _ ok,uses]
    unfold unitAt
    rw [Nat.testBit_or,Nat.testBit_and]
    cases x.testBit i <;> cases b.testBit i <;> simp <;> omega

theorem uses_le (i : Nat) (bs : List Nat) : uses i bs ≤ bs.length := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    rw [uses,List.length_cons,unitAt]
    split <;> omega

theorem allocate_bound (i : Nat) (xs bs : List Nat) (ok : allocate xs bs = true) :
    uses i xs + uses i bs ≤ bs.length := by
  induction xs generalizing bs with
  | nil => simpa [uses] using uses_le i bs
  | cons x xs ih =>
    rw [allocate,Bool.and_eq_true] at ok
    have le := ih _ ok.2
    rw [occupy_count _ _ _ ok.1,occupy_size] at le
    rw [uses]
    omega

end Multiplicidad.TablaCubica
