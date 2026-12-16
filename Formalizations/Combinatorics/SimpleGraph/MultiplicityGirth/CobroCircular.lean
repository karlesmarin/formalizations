/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DistanciaCircular
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Cobro por vecinos en una circunferencia discreta

Una asignación inyectiva de casillas en 2r posiciones satisface la cota global si cada pareja de casillas ocupadas consecutivas paga entre ambas el coste c. Cada hueco puede aportar c al total. Se suman en paralelo las posiciones y sus sucesoras, sin exigir que el conjunto de casillas sea no vacío.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Solo se emplean cuentas naturales y la permutación sucesor.

## Main results

* `sum_shift`: Invariancia de la suma por sucesión circular
* `charges_at`: Disminución de la cota global debida a huecos
-/

@[expose] public section

namespace Multiplicidad.Pareja

open scoped Classical

variable {r i c : Nat}

theorem shift_range (r : Nat) :
    (Finset.range (2*r)).image (succAt r) = Finset.range (2*r) := by
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (succ_spec (Finset.mem_range.mp hi)).1
  · rw [Finset.card_image_of_injOn (fun _ ha _ hb =>
      succ_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb))]

theorem sum_shift (r : Nat) (f : Nat → Nat) :
    (∑ i ∈ Finset.range (2*r), f (succAt r i)) = ∑ i ∈ Finset.range (2*r), f i := by
  have inj : Set.InjOn (succAt r) (↑(Finset.range (2*r)) : Set Nat) :=
    fun _ ha _ hb => succ_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
  rw [← Finset.sum_image inj,shift_range]

theorem local_charges (f : Nat → Nat) (adj : ∀ i, i < 2*r → c ≤ f i + f (succAt r i)) :
    r*c ≤ ∑ i ∈ Finset.range (2*r), f i := by
  have b := Finset.sum_le_sum (s := Finset.range (2*r))
    (fun i hi => adj i (Finset.mem_range.mp hi))
  rw [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul,Finset.sum_add_distrib,
    sum_shift,Nat.mul_assoc] at b
  omega

variable {A : Type} [Fintype A]

theorem charges_at (place : A → Nat) (cost : A → Nat) (live : ∀ a, place a < 2*r)
    (inj : Function.Injective place)
    (adj : ∀ a b, succAt r (place a) = place b → c ≤ cost a + cost b) :
    r*c ≤ (∑ a, cost a) + (2*r-Fintype.card A)*c := by
  let f (i : Nat) := if h : ∃ a, place a = i then cost h.choose else c
  have at_slot (a : A) : f (place a) = cost a := by
    have h : ∃ b, place b = place a := ⟨a,rfl⟩
    unfold f
    rw [dite_eq_left h,inj h.choose_spec]
  let S := Finset.univ.image place
  let R := Finset.range (2*r)
  have missing {i : Nat} (hi : i ∉ S) : f i = c := by
    unfold f
    split
    · rename_i h
      exact False.elim (hi (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,h.choose_spec⟩))
    · rfl
  have each (i : Nat) (_ : i < 2*r) : c ≤ f i + f (succAt r i) := by
    by_cases h : i ∈ S
    · by_cases k : succAt r i ∈ S
      · obtain ⟨a,_,eq⟩ := Finset.mem_image.mp h
        obtain ⟨b,_,eq'⟩ := Finset.mem_image.mp k
        have d := adj a b (by rw [eq,eq'])
        rw [← at_slot a,← at_slot b,eq,eq'] at d
        exact d
      · rw [missing k]; omega
    · rw [missing h]; omega
  have sub : S ⊆ R := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (live a)
  have s : (∑ i ∈ S, f i) = ∑ a, cost a := by
    unfold S
    rw [Finset.sum_image inj.injOn]
    exact Finset.sum_congr rfl (fun a _ => at_slot a)
  have m : (∑ i ∈ R \ S, f i) = (2*r - Fintype.card A)*c := by
    rw [Finset.sum_congr rfl (fun i hi => missing (Finset.mem_sdiff.mp hi).2),
      Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_sdiff_of_subset sub]
    simp [R,S,Finset.card_image_of_injective _ inj]
  rw [← m,← s,add_comm,Finset.sum_sdiff sub]
  exact local_charges f each

end Multiplicidad.Pareja
