/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CentroAntipodas

/-!
# Recorridos de extremo a extremo en las columnas antipodales

Para r impar o r=2 se añade el tramo de la columna cero. Si se
omite su enlace se requiere longitud contable uno, y en el caso
cíclico se conserva la arista de cierre para el último paso. Cada
orden es una cadena de aristas entre los mismos dos extremos y su
primer vecino permite distinguir los colores.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Ensamblaje del recorrido y puertos de salida del testigo.

## Main results

* `ending_chain`: Extremos de la parte final en la columna cero.
* `row_chain`: Cadena completa con los dos extremos y el primer vecino.
-/

@[expose] public section

namespace Multiplicidad.Pareja

variable {r p : Nat} {L : Nat → Nat}

theorem ending_chain (hr : 2 ≤ r) (hz : 0 < L 0) (term : p = 0 ∨ L 0 = 1) :
    (ending L).IsChain (Wire r p L) ∧ (ending L).head? = some (0,L 0) ∧
    (ending L).getLast? = some (0,1) := by
  refine ⟨?_,?_⟩
  · rw [ending,List.isChain_reverse,List.isChain_map,List.isChain_range]
    intro i hi
    have := show p ≤ 0 by omega
    exact (vertical this (by omega : 0 < r) (show i+1 < L 0 by omega)).symm
  · have eq : L 0 - 1 + 1 = L 0 := by omega
    simp [ending,List.getLast?_range,List.head?_range,hz.ne',eq]

theorem row_chain (hr : 2 ≤ r) (odd : r=2 ∨ r%2=1) (hp : p ≤ 1)
    (hz : 0 < L 0) (term : p = 0 ∨ L 0 = 1) (red : Bool) :
    (row r L red).IsChain (Wire r p L) ∧
    (row r L red).head? = some (0,0) ∧ (row r L red).getLast? = some (0,1) ∧
    (center r L red ++ ending L).head? = some (port r L (if red then 2*r-1 else 1)) := by
  obtain ⟨m,e,f⟩ := center_chain hr hp L red
  obtain ⟨z,a,b⟩ := ending_chain hr hz term
  rw [first_port hr odd] at e
  have first : Next r 0 (if red then 2*r-1 else 1) := by
    unfold Next
    split <;> omega
  have start := horizontal L p first
  rw [port_first L (show 0 < r by omega)] at start
  have finish := horizontal L p (last_port hr odd red)
  have last : port r L r = (0,L 0) := by simp [port]
  rw [last] at finish
  have rest := m.append z (by rw [f,a]; simpa using finish)
  have head : (center r L red ++ ending L).head? =
      some (port r L (if red then 2*r-1 else 1)) := by rw [List.head?_append,e]; rfl
  refine ⟨rest.cons (by rw [head]; simpa using start),rfl,?_,head⟩
  simp [row,List.getLast?_cons,b]

end Multiplicidad.Pareja
