/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ExtremosActivos

/-!
# Continuación a lo largo de los puertos sin enlace

Toda selección de aristas sin extremos libres y no vacía utiliza alguna arista del círculo. Si el puerto de llegada carece de enlace activo, se recorre necesariamente la arista circular siguiente. Se comprueba también la continuación en sentido inverso.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La condición exige que el enlace no pertenezca a la selección. Puede existir en el tablero completo.

## Main results

* `Frame.ring_nonempty`: Presencia de alguna arista circular
* `Frame.back`: Continuación forzada en sentido inverso
* `Frame.ahead`: Continuación forzada hacia el siguiente puerto
-/

@[expose] public section

namespace Multiplicidad.Pareja

variable {r p i a : Nat} {L : Nat → Nat} {y : Site} (A : Frame r p L)

theorem Frame.ring_nonempty : A.ring.Nonempty := by
  obtain ⟨e,he⟩ := A.nz
  induction e using Sym2.ind with
  | _ x y =>
    rcases A.wire he with h|h
    · obtain ⟨a,b,t,rfl,rfl⟩ := h
      rcases t.forward with d|d
      · subst b
        exact ⟨a,A.ring_spec.mpr ⟨t.1,he⟩⟩
      · subst a
        rw [Sym2.eq_swap] at he
        exact ⟨b,A.ring_spec.mpr ⟨t.2.1,he⟩⟩
    · have h := (A.both (A.used_of_vertical he h)).1
      rcases Finset.mem_union.mp h with u|u
      · exact ⟨_,u⟩
      obtain ⟨b,hb,_⟩ := Finset.mem_image.mp u
      exact ⟨b,hb⟩

theorem Frame.only_rim (e : s(port r L a,y) ∈ A.E) (miss : portCol r a ∉ A.used) :
    Ring r L (port r L a) y := by
  apply (A.wire e).resolve_right
  intro t
  have b := A.used_of_vertical e t
  rw [port_column] at b
  exact miss b

theorem Frame.back (ha : a ∈ A.ring) (miss : portCol r a ∉ A.used) :
    a ∈ A.ring.image (succAt r) := by
  have e := (A.ring_spec.mp ha).2
  obtain ⟨z,ne,u⟩ := A.onward e
  rcases A.rim_at u (A.only_rim u miss) with h|⟨b,hb,t,_⟩
  · exact False.elim (ne h.2.symm)
  exact Finset.mem_image.mpr ⟨b,hb,t⟩

theorem Frame.ahead (ha : a ∈ A.ring) (miss : portCol r (succAt r a) ∉ A.used) :
    succAt r a ∈ A.ring := by
  obtain ⟨bound,e⟩ := A.ring_spec.mp ha
  rw [rim,Sym2.eq_swap] at e
  obtain ⟨z,ne,u⟩ := A.onward e
  rcases A.rim_at u (A.only_rim u miss) with h|⟨b,hb,t,f⟩
  · exact h.1
  have d := succ_inj (A.ring_spec.mp hb).1 bound t
  rw [d] at f
  exact False.elim (ne f.symm)

end Multiplicidad.Pareja
