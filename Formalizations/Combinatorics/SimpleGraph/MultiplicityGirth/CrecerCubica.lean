/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EtiquetaCubica

/-!
# Crecimiento de patrones sobre vértices activos

Cuando el pivote elegido es la primera etiqueta libre, se puede escoger un vértice activo aún no utilizado, incluso al empezar otra componente. Si se encuentra un vecino no etiquetado, se lo puede situar en la siguiente etiqueta. Finalmente se añade la incidencia en los dos sentidos. Solo se exige la existencia de las aristas marcadas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Justificación de las ramas que introducen vértices. No supone que el patrón sea conexo.

## Main results

* `Picture.newLabel`: Extiende una realización por un vértice nuevo.
* `Picture.pivot`: Admite un pivote ya etiquetado o nuevo.
* `Picture.addEdge`: Permite agregar las dos orientaciones de una arista.
-/

@[expose] public section

namespace Multiplicidad.TablaCubica

open Multiplicidad.Subdivision Multiplicidad.KWW
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Multi V E}
variable {k a u v : Nat} {f : Nat → V}

theorem Picture.newLabel (h : Picture G k a f) {x : V} (hx : x ∈ active G)
    (fresh : ∀ i < k, f i ≠ x) :
    ∃ g, Picture G (k+1) a g ∧ (∀ i < k, g i = f i) ∧ g k = x := by
  let g (i : Nat) := if i = k then x else f i
  have old (i) (hi : i < k) : g i = f i := ite_eq_right hi.ne
  have last : g k = x := ite_eq_left rfl
  refine ⟨g,⟨?_,?_,?_,h.sym⟩,old,last⟩
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
    · rw [old i lt]
      exact h.activeAt i lt
    rwa [last]
  · intro i hi j hj eq
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
    · rw [old _ hi,old _ hj] at eq
      exact h.inj _ hi _ hj eq
    · rw [old _ hi,last] at eq
      exact (fresh _ hi eq).elim
    · rw [last,old _ hj] at eq
      exact (fresh _ hj eq.symm).elim
    rfl
  intro i hi j hj m
  obtain ⟨li,lj,edge⟩ := h.inc i hi j hj m
  rw [old _ li,old _ lj]
  exact ⟨by omega,by omega,edge⟩

theorem Picture.pivot (h : Picture G k a f) (small : u < (active G).card) (hu : u ≤ k) :
    ∃ g, Picture G (freshSize k u) a g := by
  rcases Nat.lt_or_eq_of_le hu with lt|rfl
  · rw [freshSize,max_eq_left lt]
    exact ⟨f,h⟩
  have size := Finset.card_image_le (s := Finset.range u) (f := f)
  rw [Finset.card_range] at size
  have ns : ¬ active G ⊆ (Finset.range u).image f :=
    fun sub => small.not_ge ((Finset.card_le_card sub).trans size)
  obtain ⟨x,hx,miss⟩ := Finset.not_subset.mp ns
  obtain ⟨g,p,_⟩ := h.newLabel hx (fun i hi eq =>
    miss (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,eq⟩))
  exact ⟨g,by simpa [freshSize] using p⟩

theorem Picture.addEdge (h : Picture G k a f) (hk : k ≤ 16) (hu : u < k) (hv : v < k)
    (adj : (readGraph G).Adj (f u) (f v)) :
    Picture G k (attach a u v) f := by
  have p := hu.trans_le hk
  have q := hv.trans_le hk
  refine ⟨h.activeAt,h.inj,?_,?_⟩
  · intro i hi j hj m
    rcases (attach_bit _ _ _ p q hj).mp m with m|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.inc i hi j hj m
    · exact ⟨hu,hv,adj⟩
    exact ⟨hv,hu,adj.symm⟩
  intro i hi j hj m
  apply (attach_bit _ _ _ p q hi).mpr
  rcases (attach_bit _ _ _ p q hj).mp m with m|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl (h.sym i hi j hj m)
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  exact Or.inr (Or.inl ⟨rfl,rfl⟩)

end

end Multiplicidad.TablaCubica
