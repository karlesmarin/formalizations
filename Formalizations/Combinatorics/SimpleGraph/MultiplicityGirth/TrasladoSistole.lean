/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ContraerCero

/-!
# Reasignación de longitudes en las aristas que se contraen

Se anula la longitud de una arista cuyo bit es siempre cero, sin alterar los pesos de las palabras del código. Cuando dos coordenadas toman siempre el mismo valor, se puede trasladar toda la longitud de la primera a la segunda sin alterar el coste total ni el peso de ninguna palabra.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Esta operación sobre los pesos enteros no negativos prepara las contracciones del lema 2.2 de Kennard, Wiemeler y Wilking. Se permite que el coste baje al eliminar una columna nula.

## Main results

* `trim_state`: Una coordenada nula puede recibir peso cero sin disminuir la distancia
* `transfer_sum`: Trasladar la masa entre dos etiquetas que o bien pertenecen juntas o bien quedan fuera de un conjunto conserva su suma
* `transfer_state`: Dos columnas idénticas se pueden agrupar sin pérdida de distancia
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Nucleos
open scoped Classical
noncomputable section

variable {V E : Type}

def trim (i : E) (w : E → Nat) (k : E) : Nat := if k = i then 0 else w k

def transfer (i j : E) (w : E → Nat) (k : E) : Nat :=
  trim i w k + if k = j then w i else 0

theorem transfer_self (w : E → Nat) (i : E) : transfer i i w = w := by
  funext k
  by_cases eq : k = i <;> simp [transfer,trim,eq]

theorem transfer_zero (w : E → Nat) {i j : E} (ne : i ≠ j) : transfer i j w i = 0 := by
  simp [transfer,trim,ne]

theorem transfer_sum (w : E → Nat) {i j : E} (T : Finset E) (eq : i ∈ T ↔ j ∈ T) :
    (∑ e ∈ T, transfer i j w e) = ∑ e ∈ T, w e := by
  have formula (k : E) : (∑ e ∈ T, transfer i k w e) =
      (∑ e ∈ T, trim i w e) + if k ∈ T then w i else 0 := by
    simp [transfer,Finset.sum_add_distrib]
  have same := formula i
  simp only [transfer_self,eq] at same
  exact (formula j).trans same.symm

variable [Fintype E] {G : Multi V E} {i j : E} {w : E → Nat} {b d m : Nat}

theorem trim_le (w : E → Nat) (i : E) : cost (trim i w) ≤ cost w := by
  apply Finset.sum_le_sum
  intro k _
  by_cases eq : k = i <;> simp [trim,eq]

theorem trim_state (state : Realizes G b d m w) (absent : ∀ x, Valid G x → x i = 0) :
    Realizes G b d (cost (trim i w)) (trim i w) := by
  refine ⟨state.1,?_,rfl⟩
  intro x hx ne
  refine (state.2.1 _ hx ne).trans_eq ?_
  apply Finset.sum_congr rfl
  intro k hk
  have diff : k ≠ i := fun h => (Finset.mem_filter.mp hk).2 (h.symm ▸ absent x hx)
  simp [trim,diff]

theorem transfer_state (state : Realizes G b d m w)
    (same : ∀ x, Valid G x → x i = x j) : Realizes G b d m (transfer i j w) := by
  refine ⟨state.1,?_,(transfer_sum w Finset.univ (by simp : i ∈ Finset.univ ↔ j ∈ Finset.univ)).trans
    state.2.2⟩
  intro x hx ne
  have eq : i ∈ support x ↔ j ∈ support x := by simp [support,same x hx]
  exact (state.2.1 _ hx ne).trans_eq (transfer_sum w _ eq).symm

end

end Multiplicidad.KWW
