/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ExtremosActivos

/-!
# Recuento de aristas del círculo y los enlaces activos

El número de aristas seleccionadas en un tablero de r≥2 pares es al menos la suma del cardinal de los índices circulares activos y de las longitudes de las columnas utilizadas. Se verifica la disjunción de las aristas de columnas distintas y de las del círculo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Este cómputo sirve para longitudes positivas arbitrarias y no necesita que las aristas elegidas formen un solo ciclo.

## Main results

* `Frame.weight`: Recuento conjunto del círculo y de los enlaces íntegros
-/

@[expose] public section

namespace Multiplicidad.Pareja

def railSet (L : Nat → Nat) (i : Nat) := (Finset.range (L i)).image (rail i)

variable {r p i j : Nat} {L : Nat → Nat} (A : Frame r p L)

theorem railSet_card (L : Nat → Nat) (i : Nat) : (railSet L i).card = L i := by
  have inj : Function.Injective (rail i) := fun _ _ h => (rail_inj h).2
  rw [railSet,Finset.card_image_of_injective _ inj,Finset.card_range]

theorem railSet_apart (L : Nat → Nat) (ne : i ≠ j) : Disjoint (railSet L i) (railSet L j) := by
  refine Finset.disjoint_left.mpr ?_
  intro e h k
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨v,_,eq⟩ := Finset.mem_image.mp k
  exact ne (rail_inj eq.symm).1

theorem Frame.weight :
    A.ring.card + (∑ i ∈ A.used, L i) ≤ A.E.card := by
  let R := A.ring.image (rim r L)
  let S := A.used.biUnion (railSet L)
  have incl : R ∪ S ⊆ A.E := by
    intro e he
    rcases Finset.mem_union.mp he with h|h
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact (A.ring_spec.mp ha).2
    · obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact A.all_rails hi (Finset.mem_range.mp hj)
  have apart : Disjoint R S := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hh
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h
    exact rim_rail A.size (A.ring_spec.mp ha).1 L i j eq.symm
  have sizeR : R.card = A.ring.card := by
    exact Finset.card_image_of_injOn (fun _ ha _ hb => rim_inj A.size A.pos
      (A.ring_spec.mp ha).1 (A.ring_spec.mp hb).1)
  have sizeS : S.card = ∑ i ∈ A.used, L i := by
    unfold S
    rw [Finset.card_biUnion (fun _ _ _ _ h => railSet_apart L h)]
    exact Finset.sum_congr rfl (fun i _ => railSet_card L i)
  have h := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint apart,sizeR,sizeS] at h
  exact h

end Multiplicidad.Pareja
