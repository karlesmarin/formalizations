/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CobroCircular

/-!
# Independencia y saturación de posiciones en una circunferencia

Un conjunto de posiciones sin vecinos consecutivos en 2r casillas tiene cardinal a lo sumo r. Si alcanza r, cada hueco es seguido por una posición ocupada, así que dos huecos distintos distan al menos dos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La prueba usa la disjunción respecto a la imagen por la permutación sucesor. Vale también para conjuntos vacíos.

## Main results

* `separated_count`: Cardinal de las posiciones y caracterización usada en caso de igualdad
* `hole_gap`: Distancia mínima entre dos huecos distintos cuando se satura la cota
-/

@[expose] public section

namespace Multiplicidad.Pareja

open scoped Classical

variable {S : Finset Nat} {r i j : Nat}

theorem separated_count (sub : S ⊆ Finset.range (2*r))
    (sep : ∀ {i}, i ∈ S → succAt r i ∉ S) :
    S.card ≤ r ∧ (S.card = r → ∀ i, i < 2*r → i ∉ S → succAt r i ∈ S) := by
  have bound {x} (hx : x ∈ S) : x < 2*r := Finset.mem_range.mp (sub hx)
  have inj : Set.InjOn (succAt r) (S : Set Nat) := fun _ h _ k => succ_inj (bound h) (bound k)
  have apart : Disjoint S (S.image (succAt r)) := by
    refine Finset.disjoint_left.mpr ?_
    intro x h k
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp k
    exact sep hy h
  have small : S ∪ S.image (succAt r) ⊆ Finset.range (2*r) := by
    intro x hx
    rcases Finset.mem_union.mp hx with a|a
    · exact sub a
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp a
    exact Finset.mem_range.mpr (succ_spec (bound hy)).1
  have size := Finset.card_union_of_disjoint apart
  rw [Finset.card_image_of_injOn inj] at size
  have upper := Finset.card_le_card small
  rw [Finset.card_range] at upper
  refine ⟨by omega,?_⟩
  intro full x hx miss
  have eq := Finset.eq_of_subset_of_card_le small (by rw [Finset.card_range]; omega)
  have h := Finset.mem_range.mpr (succ_spec hx).1
  rw [← eq,Finset.mem_union] at h
  refine h.resolve_right ?_
  intro b
  obtain ⟨y,hy,m⟩ := Finset.mem_image.mp b
  exact miss (succ_inj (bound hy) hx m ▸ hy)

theorem hole_gap (full : ∀ i, i < 2*r → i ∉ S → succAt r i ∈ S)
    (hi : i < 2*r) (hj : j < 2*r) (a : i ∉ S) (b : j ∉ S) (ne : i ≠ j) :
    2 ≤ gap r i j := by
  have nz := mt (gap_zero hi hj).mp ne
  by_contra miss
  rcases gap_one hi hj (by omega) with e|e
  · exact b (e ▸ full i hi a)
  · exact a (e ▸ full j hj b)

end Multiplicidad.Pareja
