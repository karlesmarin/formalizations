/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RecorrerPuertos

/-!
# Cobertura de los extremos y separación de las columnas cortas

Cada enlace utilizado aporta dos puertos distintos que deben quedar cubiertos por las aristas circulares activas. Se necesitan al menos tantas aristas circulares como enlaces. Cuando r y todos los índices activos son impares se necesita al menos una arista circular adicional, pues dos puertos consecutivos no pueden corresponder ambos a columnas impares.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Este resultado incluye el caso excepcional de dos enlaces cortos del testigo.

## Main results

* `Frame.min_rim`: Cota de una arista del círculo por cada enlace elegido
* `Frame.extra_rim`: Desigualdad estricta si solo hay columnas impares y r es impar
-/

@[expose] public section

namespace Multiplicidad.Pareja

variable {r p i a : Nat} {L : Nat → Nat} (A : Frame r p L)

def Frame.ports := A.used ∪ A.used.image (r+·)

theorem Frame.nports : A.ports.card = 2*A.used.card := by
  have dis : Disjoint A.used (A.used.image (r+·)) := by
    refine Finset.disjoint_left.mpr ?_
    intro x h k
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp k
    have := (A.live h).2
    omega
  have inj : Function.Injective (r+·) := fun _ _ h => Nat.add_left_cancel h
  rw [Frame.ports,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ inj]
  omega

theorem Frame.port_active (h : a ∈ A.ports) : portCol r a ∈ A.used := by
  rcases Finset.mem_union.mp h with k|k
  · rw [portCol,ite_eq_left (A.live k).2]
    exact k
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp k
  simpa [portCol] using hi

theorem Frame.covered : A.ports ⊆ A.ends := by
  intro x hx
  rcases Finset.mem_union.mp hx with k|k
  · exact (A.both k).1
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp k
  exact (A.both hi).2

theorem Frame.end_count : A.ends.card ≤ 2*A.ring.card := by
  have h := Finset.card_union_le A.ring (A.ring.image (succAt r))
  have g : (A.ring.image (succAt r)).card ≤ A.ring.card := Finset.card_image_le
  unfold Frame.ends
  omega

theorem Frame.min_rim : A.used.card ≤ A.ring.card := by
  have h := (Finset.card_le_card A.covered).trans A.end_count
  rw [A.nports] at h
  omega

theorem odd_apart (odd : r%2 = 1) (ha : a < 2*r) (left : portCol r a % 2 = 1) :
    portCol r (succAt r a) % 2 ≠ 1 := by
  unfold portCol at left ⊢
  unfold succAt
  split_ifs at * <;> omega

theorem Frame.extra_rim (odd : r%2 = 1) (short : ∀ i ∈ A.used, i%2 = 1) :
    A.used.card < A.ring.card := by
  by_contra miss
  have all := Finset.eq_of_subset_of_card_le A.covered (by
    rw [A.nports]
    have := A.end_count
    omega)
  obtain ⟨a,ha⟩ := A.ring_nonempty
  have h : a ∈ A.ports := by
    rw [all]
    exact Finset.mem_union.mpr (Or.inl ha)
  have k : succAt r a ∈ A.ports := by
    rw [all]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ ha))
  exact odd_apart odd (A.ring_spec.mp ha).1 (short _ (A.port_active h))
    (short _ (A.port_active k))

end Multiplicidad.Pareja
