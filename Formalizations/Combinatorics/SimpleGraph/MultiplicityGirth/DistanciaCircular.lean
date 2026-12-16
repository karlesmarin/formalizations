/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Tactic.SplitIfs

/-!
# Distancia, siguiente puerto y antípoda en un círculo par

Para posiciones naturales entre 0 y 2r−1 se calcula la distancia
circular por el menor arco. Se prueban las fórmulas del sucesor y
la antípoda y que las distancias desde dos antípodas al mismo
puerto suman r. Son identidades aritméticas sobre las posiciones,
sin hipótesis acerca de un grafo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Aritmética de posiciones para el recuento en un círculo de la pareja.

## Main results

* `anti_succ`: La antípoda conmuta con el siguiente puerto.
* `opposite_gap`: Las distancias desde dos antípodas al mismo puerto suman r.
* `gap_one`: Los únicos puertos a distancia uno son los vecinos.
-/

@[expose] public section

namespace Multiplicidad.Pareja

def succAt (r i : Nat) : Nat := if i+1 < 2*r then i+1 else 0

def antipode (r i : Nat) : Nat := if i < r then r+i else i-r

def gap (r i j : Nat) : Nat := min (i-j+(j-i)) (2*r-(i-j+(j-i)))

variable {r i j : Nat}

theorem succ_spec (hi : i < 2*r) : succAt r i < 2*r ∧ succAt r i ≠ i := by
  unfold succAt
  split <;> omega

theorem succ_inj (hi : i < 2*r) (hj : j < 2*r) (h : succAt r i = succAt r j) :
    i = j := by
  unfold succAt at h
  split_ifs at h <;> omega

theorem anti_bound (hi : i < 2*r) : antipode r i < 2*r := by
  unfold antipode
  split <;> omega

theorem anti_invol (hi : i < 2*r) : antipode r (antipode r i) = i := by
  by_cases a : i < r
  · have b : ¬r+i < r := by omega
    simp [antipode,a,b]
  · have b : i-r < r := by omega
    simp [antipode,a,b,Nat.add_sub_of_le (show r ≤ i by omega)]

theorem anti_succ (hi : i < 2*r) :
    antipode r (succAt r i) = succAt r (antipode r i) := by
  unfold antipode succAt
  split_ifs <;> omega

theorem gap_succ (hi : i < 2*r) : gap r i (succAt r i) = 1 := by
  unfold gap succAt
  split <;> omega

theorem gap_bound (hi : i < 2*r) (hj : j < 2*r) : gap r i j ≤ r := by
  unfold gap
  omega

theorem opposite_gap (hi : i < 2*r) (hj : j < 2*r) :
    gap r i j + gap r (antipode r i) j = r := by
  unfold gap antipode
  split <;> omega

theorem gap_zero (hi : i < 2*r) (hj : j < 2*r) : gap r i j = 0 ↔ i = j := by
  unfold gap
  omega

theorem gap_one (hi : i < 2*r) (hj : j < 2*r) :
    gap r i j = 1 → j = succAt r i ∨ i = succAt r j := by
  unfold gap succAt
  split_ifs <;> omega

end Multiplicidad.Pareja
