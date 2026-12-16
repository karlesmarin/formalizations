/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.IndicesTablero

/-!
# Conteo de una sucesión de aristas consecutivas del círculo

El avance circular de menos de 2r pasos no repite posición. Si se avanza menos de r pasos positivos tampoco se vuelve a la columna inicial. Un conjunto de índices que empieza en una posición y contiene cada paso exigido tiene al menos el cardinal de la sucesión.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. No se presupone el avance a través de un puerto de enlace. El lema explicita las hipótesis de cada paso.

## Main results

* `jump_new`: Antes del semicírculo no se alcanza la primera columna
* `advance_count`: Cardinal mínimo de una sucesión activa de aristas circulares
-/

@[expose] public section

namespace Multiplicidad.Pareja

def jump (r a t : Nat) := if a+t < 2*r then a+t else a+t-2*r

variable {r a b n t : Nat} {R : Finset Nat}

theorem jump_zero (ha : a < 2*r) : jump r a 0 = a := by
  simp [jump,ha]

theorem jump_step (ha : a < 2*r) (ht : t+1 < 2*r) :
    jump r a (t+1) = succAt r (jump r a t) := by
  unfold jump succAt
  split_ifs <;> omega

theorem jump_inj (hu : b < 2*r) (ht : t < 2*r)
    (eq : jump r a b = jump r a t) : b = t := by
  unfold jump at eq
  split_ifs at eq <;> omega

theorem jump_new (ht : t < r) (pos : 0 < t) :
    portCol r (jump r a t) ≠ portCol r a := by
  unfold portCol jump
  split_ifs <;> omega

theorem advance_count (ha : a < 2*r) (first : a ∈ R) (len : n ≤ 2*r)
    (next : ∀ t, t+1 < n → jump r a t ∈ R → succAt r (jump r a t) ∈ R) :
    n ≤ R.card := by
  have inside {i : Nat} (hi : i < n) : jump r a i ∈ R := by
    induction i with
    | zero => rwa [jump_zero ha]
    | succ i ih =>
      rw [jump_step ha (by omega)]
      exact next i hi (ih (by omega))
  have sub : (Finset.range n).image (jump r a) ⊆ R := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact inside (Finset.mem_range.mp hi)
  have short {i : Nat} (hi : i ∈ Finset.range n) : i < 2*r :=
    (Finset.mem_range.mp hi).trans_le len
  have inj : Set.InjOn (jump r a) (↑(Finset.range n) : Set Nat) :=
    fun _ hb _ ht => jump_inj (short hb) (short ht)
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj,Finset.card_range] at h
  exact h

end Multiplicidad.Pareja
