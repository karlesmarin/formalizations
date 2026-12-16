/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.FilasCubicas
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

/-!
# Prueba del recuento de tres vecinos distintos

La operación x AND (x−1) elimina exactamente un índice activo si x no es nulo. Se deduce que dos iteraciones dejan una máscara no nula exactamente cuando la máscara inicial tiene al menos tres índices. La versión finita se restringe a dieciséis posiciones y se aplica a una fila de la matriz de incidencia.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Justificación simbólica de la condición de grado del comprobador. No coacciona el grado a tres fuera del caso cúbico.

## Main results

* `erase_one`: Se elimina exactamente una posición activa.
* `three_row`: Prueba del test de tres vecinos.
-/

@[expose] public section

namespace Multiplicidad.TablaCubica

theorem bit_zero (x : Nat) : x.testBit 0 = true ↔ x%2 = 1 := by
  simp [Nat.testBit_eq_decide_div_mod_eq]

theorem erase_one (x : Nat) (nz : x ≠ 0) :
    ∃ i, x.testBit i = true ∧
      ∀ j, (eraseBit x).testBit j = true ↔ j ≠ i ∧ x.testBit j = true := by
  by_cases odd : x%2 = 1
  · refine ⟨0,(bit_zero x).mpr odd,?_⟩
    rintro (_|j)
    · rw [eraseBit,Nat.testBit_and,Bool.and_eq_true,bit_zero,bit_zero]
      omega
    rw [eraseBit,Nat.testBit_and,Nat.testBit_succ,Nat.testBit_succ]
    have div : (x-1)/2=x/2 := by omega
    simp [div]
  have lt : x/2 < x := by omega
  obtain ⟨i,hi,rest⟩ := erase_one (x/2) (by omega)
  refine ⟨i+1,by rwa [Nat.testBit_succ],?_⟩
  rintro (_|j)
  · rw [eraseBit,Nat.testBit_and,Bool.and_eq_true,bit_zero,bit_zero]
    omega
  have div : (x-1)/2=x/2-1 := by omega
  rw [eraseBit,Nat.testBit_and,Nat.testBit_succ,Nat.testBit_succ,div]
  simpa only [eraseBit,Nat.testBit_and,ne_eq,Nat.succ.injEq] using rest j
termination_by x

def onBits (x : Nat) := (Finset.range 16).filter (fun i => x.testBit i = true)

theorem index_lt {x i : Nat} (hx : x < 65536) (hi : x.testBit i = true) : i < 16 := by
  by_contra h
  have le : 65536 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt h)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx le)] at hi
  contradiction

theorem mem_onBits {x i : Nat} (hx : x < 65536) :
    i ∈ onBits x ↔ x.testBit i = true := by
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (index_lt hx h),h⟩⟩

theorem bits_nonempty {x : Nat} (hx : x < 65536) :
    0 < (onBits x).card ↔ x ≠ 0 := by
  rw [Finset.card_pos]
  constructor
  · rintro ⟨i,hi⟩ rfl
    simp [onBits] at hi
  intro h
  obtain ⟨i,hi,_⟩ := erase_one x h
  exact ⟨i,(mem_onBits hx).mpr hi⟩

theorem erase_lt {x : Nat} (hx : x < 65536) : eraseBit x < 65536 :=
  Nat.lt_of_le_of_lt Nat.and_le_left hx

theorem erase_card {x : Nat} (hx : x < 65536) :
    (onBits (eraseBit x)).card = (onBits x).card-1 := by
  by_cases hz : x = 0
  · subst x
    simp [eraseBit,onBits]
  obtain ⟨i,hi,rest⟩ := erase_one x hz
  have eq : onBits (eraseBit x) = (onBits x).erase i := by
    ext j
    rw [mem_onBits (erase_lt hx),Finset.mem_erase,mem_onBits hx,rest]
  rw [eq,Finset.card_erase_of_mem ((mem_onBits hx).mpr hi)]

theorem row_lt (a i : Nat) : row a i < 65536 :=
  Nat.lt_succ_of_le Nat.and_le_right

theorem three_row (a i : Nat) :
    three (row a i) = true ↔ 3 ≤ (onBits (row a i)).card := by
  have lt := row_lt a i
  rw [three,bne_iff_ne,← bits_nonempty (erase_lt (erase_lt lt)),erase_card (erase_lt lt),
    erase_card lt]
  omega

end Multiplicidad.TablaCubica
