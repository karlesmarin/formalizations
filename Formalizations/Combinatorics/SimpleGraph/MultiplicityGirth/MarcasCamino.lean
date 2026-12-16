/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Huecos entre índices marcados de un recorrido

En una colección finita de posiciones naturales hasta N se toman
como inicios las distintas de la última. Para cada inicio se define la
marca siguiente. Los intervalos semiabiertos entre ambas posiciones son
positivos, disjuntos y suman a lo sumo N. Se incluye el caso sin marcas.
No se utiliza una elección de orden externa.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Primer paso de la construcción de los tramos comunes del empaquetamiento para varios caminos.

## Main results

* `start_count`: Recuento de los inicios.
* `next_bounds`: Propiedades de la marca siguiente.
* `gap_total`: Cota para la suma de las longitudes.
-/

@[expose] public section

namespace Multiplicidad.Tramos

open Finset
open scoped Classical

def starts (P : Finset Nat) := P.filter (fun i => ∃ j ∈ P, i < j)

def following (P : Finset Nat) (i : Nat) :=
  if h : (P.filter (i < ·)).Nonempty then (P.filter (i < ·)).min' h else i

def spanAt (P : Finset Nat) (i : Nat) := Ico i (following P i)

variable {P : Finset Nat} {i j : Nat}

theorem mem_starts : i ∈ starts P ↔ i ∈ P ∧ ∃ j ∈ P, i < j := mem_filter

theorem start_count (P : Finset Nat) : (starts P).card = P.card - 1 := by
  by_cases ne : P.Nonempty
  · have eq : starts P = P.erase (P.max' ne) := by
      ext k
      rw [mem_starts,mem_erase]
      constructor
      · rintro ⟨hk,j,hj,hlt⟩
        exact ⟨ne_of_lt (hlt.trans_le (P.le_max' j hj)),hk⟩
      · rintro ⟨hne,hk⟩
        exact ⟨hk,_,P.max'_mem ne,lt_of_le_of_ne (P.le_max' k hk) hne⟩
    rw [eq,card_erase_of_mem (P.max'_mem ne)]
  · rw [not_nonempty_iff_eq_empty.mp ne]
    simp [starts]

theorem next_bounds (hi : i ∈ starts P) :
    i < following P i ∧ following P i ∈ P ∧ ∀ j ∈ P, i < j → following P i ≤ j := by
  obtain ⟨_,j,hj,hij⟩ := mem_starts.mp hi
  have ne : (P.filter (i < ·)).Nonempty := ⟨j,mem_filter.mpr ⟨hj,hij⟩⟩
  rw [following,dite_eq_left ne]
  obtain ⟨a,b⟩ := mem_filter.mp (min'_mem _ ne)
  exact ⟨b,a,fun k hk lt => min'_le _ k (mem_filter.mpr ⟨hk,lt⟩)⟩

theorem gaps_disjoint (P : Finset Nat) :
    (↑(starts P) : Set Nat).PairwiseDisjoint (spanAt P) := by
  intro i hi j hj ne
  have a := (next_bounds hi).2.2 _ (mem_starts.mp hj).1
  have b := (next_bounds hj).2.2 _ (mem_starts.mp hi).1
  apply disjoint_left.mpr
  intro k hk hk'
  obtain ⟨lo,up⟩ := mem_Ico.mp hk
  obtain ⟨lo',up'⟩ := mem_Ico.mp hk'
  omega

theorem gap_total {N : Nat} (bound : ∀ i ∈ P, i ≤ N) :
    ∑ i ∈ starts P, (following P i - i) ≤ N := by
  have sub : (starts P).biUnion (spanAt P) ⊆ range N := by
    intro k hk
    obtain ⟨i,hi,hk⟩ := mem_biUnion.mp hk
    exact mem_range.mpr ((mem_Ico.mp hk).2.trans_le (bound _ (next_bounds hi).2.1))
  have card := card_le_card sub
  rw [card_biUnion (gaps_disjoint P),card_range] at card
  simpa [spanAt] using card

end Multiplicidad.Tramos
