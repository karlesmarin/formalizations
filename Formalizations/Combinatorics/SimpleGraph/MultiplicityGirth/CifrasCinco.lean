/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CoberturaDoble
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# Del cubo de máscaras a las coordenadas de dos cuerpos finitos

Las cifras de los enteros menores que 32 y que 243 dan sendas
equivalencias con cinco coordenadas sobre los cuerpos de dos y tres
elementos. La lectura natural de cada producto escalar coincide con
la operación en el cuerpo correspondiente. Es un cambio de notación
para cinco cifras, sin hipótesis de independencia de columnas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Traducción de la cobertura verificada al lenguaje de las matrices.

## Main results

* `restore_two`: Recuperación de un índice mediante sus cinco bits.
* `restore_three`: Recuperación de un índice mediante sus cinco cifras ternarias.
* `binary_val`: Interpretación del producto binario.
* `ternary_val`: Interpretación del producto ternario sobre bits.
-/

@[expose] public section

namespace Multiplicidad.BasesCinco

open Multiplicidad.Mascaras

def readTwo (x : Fin 32) (i : Fin 5) : ZMod 2 := digit 2 x.val i.val

def readThree (c : Fin 243) (i : Fin 5) : ZMod 3 := digit 3 c.val i.val

def restore {k : Nat} (v : Fin 5 → ZMod k) : Nat :=
  (v 0).val * k^0 + (v 1).val * k^1 + (v 2).val * k^2 + (v 3).val * k^3 + (v 4).val * k^4

theorem restore_two (x : Fin 32) : restore (readTwo x) = x.val := by
  revert x
  decide +kernel

theorem restore_three (x : Fin 243) : restore (readThree x) = x.val := by
  revert x
  decide +kernel

theorem zero_two : readTwo 0 = 0 := by
  funext i
  simp [readTwo,digit]

theorem zero_three : readThree 0 = 0 := by
  funext i
  simp [readThree,digit]

noncomputable def packTwo : Fin 32 ≃ (Fin 5 → ZMod 2) :=
  Equiv.ofBijective readTwo ((Fintype.bijective_iff_injective_and_card _).mpr (by
    constructor
    · intro a b eq
      apply Fin.ext
      rw [← restore_two a,eq,restore_two]
    · rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,ZMod.card]
      decide))

noncomputable def packThree : Fin 243 ≃ (Fin 5 → ZMod 3) :=
  Equiv.ofBijective readThree ((Fintype.bijective_iff_injective_and_card _).mpr (by
    constructor
    · intro a b eq
      apply Fin.ext
      rw [← restore_three a,eq,restore_three]
    · rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,ZMod.card]
      decide))

theorem scalar_val (k x a : Nat) :
    scalar k x a =
      (∑ i : Fin 5, (digit 2 x i.val : ZMod k) * (digit k a i.val : ZMod k)).val := by
  unfold scalar
  rw [← ZMod.val_natCast]
  simp only [Fin.sum_univ_succ,Fintype.sum_empty,add_zero,← add_assoc,Nat.cast_add,Nat.cast_mul]
  rfl

theorem binary_val (x a : Fin 32) :
    binary x a = (∑ i, readTwo x i * readTwo a i).val :=
  scalar_val 2 x.val a.val

theorem ternary_val (x : Fin 32) (c : Fin 243) :
    ternary x c = (∑ i, (digit 2 x.val i.val : ZMod 3) * readThree c i).val :=
  scalar_val 3 x.val c.val

end Multiplicidad.BasesCinco
