/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SelectorCoberturas

/-!
# Verificación de tablas por bloques

La búsqueda de profundidad tres con las 32 alternativas inicialmente
habilitadas se comprueba por segmentos de celdas. Cada segmento se
verifica con el resto de la tabla todavía presente, para no perder
restricciones que cruzan el corte. Se obtiene un índice menor que 32
para cualquier conjunto de al menos dieciséis puntos del cubo. Todavía
no se identifica aquí el índice con una familia de seis palabras.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La división en segmentos reduce la memoria máxima del núcleo de Lean sin cambiar la búsqueda.

## Main results

* `segment_join`: Ensamblaje de un segmento con sus restricciones posteriores.
* `selected`: Existencia del índice anunciado en la tabla aceptada.
-/

@[expose] public section

namespace Multiplicidad.Mascaras

def segment (P : Cell → List Cell → Bool) (tail : List Cell) : List Cell → Bool
  | [] => true
  | e::es => P e (es ++ tail) && segment P tail es

def first (e : Cell) (T : List Cell) : Bool :=
  let h := 4294967295 &&& e.1
  let w := 4294967295 &&& e.2
  search 2 h w (narrow h w T)

theorem segment_join {P : Cell → List Cell → Bool} {tail chunk : List Cell}
    (checked : segment P tail chunk = true) (ending : choices P tail = true) :
    choices P (chunk ++ tail) = true := by
  induction chunk with
  | nil => exact ending
  | cons e es ih =>
    rw [segment,Bool.and_eq_true] at checked
    rw [List.cons_append,choices,Bool.and_eq_true]
    exact ⟨checked.1, ih checked.2⟩

theorem all_choices {C : List Cell} (ok : choices first C = true) :
    search 3 4294967295 4294967295 C = true := by
  rw [search,Bool.or_eq_true]
  right
  rw [Bool.and_eq_true]
  exact ⟨by decide,ok⟩

theorem inside_all (S : Finset (Fin 32)) : Inside S 4294967295 := by
  have all : ∀ i : Fin 32, Nat.testBit 4294967295 i.val = true := by decide +kernel
  exact fun i _ => all i

theorem witness_lt {i : Nat} (h : Nat.testBit 4294967295 i = true) : i < 32 := by
  by_contra ge
  have big := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt ge)
  have low : 4294967295 < 2^i := lt_of_lt_of_le (by decide : 4294967295 < 2^32) big
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt low] at h
  contradiction

theorem selected {S : Finset (Fin 32)} {C : List Cell} (card : 16 ≤ S.card)
    (ok : choices first C = true) :
    ∃ i : Fin 32, ∀ e ∈ C, Inside S e.1 → e.2.testBit i.val = true := by
  obtain ⟨i,hi,rest⟩ := search_sound card (inside_all S) (all_choices ok)
  exact ⟨⟨i,witness_lt hi⟩,rest⟩

end Multiplicidad.Mascaras
