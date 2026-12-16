/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.BloquesAntipodas
public import Mathlib.Data.List.Chain
public import Mathlib.Tactic.SplitIfs

/-!
# Los enlaces consecutivos de un recorrido se unen por el círculo

Para r impar o r=2 se calculan los puertos de entrada y salida
del primer y último enlace de cada color. Entre dos enlaces se
comprueba la adyacencia de sus puertos por las dos orientaciones
opuestas del orden de índices. Las aristas interiores se recorren
en el sentido que corresponde a la paridad del índice.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Traslación de cada color escrita mediante índices crecientes y decrecientes, incluido r=2.

## Main results

* `first_port`: El primer vecino de cero es 1 o 2r−1 según el color.
* `beside`: La salida de una columna es adyacente a la entrada de la siguiente.
* `block_links`: Las columnas vivas se recorren por aristas verticales.
-/

@[expose] public section

namespace Multiplicidad.Pareja

def entry (r : Nat) (red : Bool) (i : Nat) : Nat :=
  if towards r red i then r+i else i

def exitPort (r : Nat) (red : Bool) (i : Nat) : Nat :=
  if towards r red i then i else r+i

def stepIndex (red : Bool) (i j : Nat) : Prop :=
  if red then j+1=i else i+1=j

def initial (r : Nat) (red : Bool) : Nat := if red then r-1 else 1

def finalIndex (r : Nat) (red : Bool) : Nat := if red then 1 else r-1

variable {r i j p : Nat} {red : Bool} {L : Nat → Nat}

theorem first_port (hr : 2 ≤ r) (odd : r=2 ∨ r%2=1) (red : Bool) :
    entry r red (initial r red) = if red then 2*r-1 else 1 := by
  cases red <;> simp [entry,towards,initial]
  split_ifs <;> omega

theorem last_port (hr : 2 ≤ r) (odd : r=2 ∨ r%2=1) (red : Bool) :
    Next r (exitPort r red (finalIndex r red)) r := by
  cases red <;> simp [Next,exitPort,towards,finalIndex] <;> split_ifs <;> omega

theorem beside (ai : 1 ≤ i) (bi : i < r) (aj : 1 ≤ j) (bj : j < r)
    (step : stepIndex red i j) :
    Next r (exitPort r red i) (entry r red j) := by
  unfold Next entry exitPort towards
  simp only [decide_eq_true_eq]
  unfold stepIndex at step
  split at step <;> split_ifs <;> omega

theorem entry_site (hi : i < r) (L : Nat → Nat) (red : Bool) :
    (block r L red i).head? = some (port r L (entry r red i)) := by
  unfold block entry
  split <;> simp [column,List.head?_range,List.getLast?_range,port_first L hi,port_second]

theorem exit_site (hi : i < r) (L : Nat → Nat) (red : Bool) :
    (block r L red i).getLast? = some (port r L (exitPort r red i)) := by
  unfold block exitPort
  split <;> simp [column,List.head?_range,List.getLast?_range,port_first L hi,port_second]

theorem block_links (hi : p ≤ i) (b : i < r) (L : Nat → Nat) (red : Bool) :
    (block r L red i).IsChain (Wire r p L) := by
  unfold block column
  split
  · rw [List.isChain_reverse,List.isChain_map,List.isChain_range_succ]
    exact fun _ h => (vertical hi b h).symm
  · rw [List.isChain_map,List.isChain_range_succ]
    exact fun _ h => vertical hi b h

end Multiplicidad.Pareja
