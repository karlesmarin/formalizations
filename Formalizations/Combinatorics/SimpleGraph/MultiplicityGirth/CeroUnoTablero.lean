/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AvanceCircular
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RecorrerPuertos

/-!
# Ciclos sin enlace o con un solo enlace

Cuando ninguna columna está activa, la continuación sin retroceso exige el círculo entero. Si hay una sola, se recorre como mínimo un semicírculo. En este segundo caso, si falta el predecesor de una arista activa, su primer puerto debe pertenecer al único enlace. Los siguientes r−1 pasos son entonces forzosos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Se obtienen cotas inferiores también para selecciones que no sean ciclos simples.

## Main results

* `Frame.no_links`: Las 2r aristas del círculo son necesarias sin enlaces
* `Frame.one_link`: Se requieren al menos r aristas circulares al usar un único enlace
-/

@[expose] public section

namespace Multiplicidad.Pareja

variable {r p : Nat} {L : Nat → Nat} (A : Frame r p L)

theorem Frame.no_links (empty : A.used.card = 0) : 2*r ≤ A.ring.card := by
  obtain ⟨a,ha⟩ := A.ring_nonempty
  refine advance_count (A.ring_spec.mp ha).1 ha (le_refl _) ?_
  intro t _ h
  apply A.ahead h
  rw [Finset.card_eq_zero.mp empty]
  simp

theorem Frame.one_link (one : A.used.card = 1) : r ≤ A.ring.card := by
  by_cases all : A.ring ⊆ A.ring.image (succAt r)
  · have eq := Finset.eq_of_subset_of_card_le all Finset.card_image_le
    obtain ⟨a,ha⟩ := A.ring_nonempty
    refine advance_count (A.ring_spec.mp ha).1 ha (by omega) ?_
    intro t _ h
    exact (show A.ring.image (succAt r) ⊆ A.ring by rw [← eq]) (Finset.mem_image_of_mem _ h)
  obtain ⟨a,ha,miss⟩ := Finset.not_subset.mp all
  have act : portCol r a ∈ A.used := by
    by_contra absent
    exact miss (A.back ha absent)
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp one
  rw [hi,Finset.mem_singleton] at act
  have small := (A.ring_spec.mp ha).1
  refine advance_count small ha (by omega) ?_
  intro t ht h
  apply A.ahead h
  rw [hi,Finset.mem_singleton,← jump_step small (by omega),← act]
  exact jump_new ht (by omega)

end Multiplicidad.Pareja
