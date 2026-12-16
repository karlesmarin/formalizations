/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EnlaceEntero

/-!
# Los dos extremos de un enlace tocan el círculo

En un puerto hay como máximo una arista vertical. Una familia de aristas sin extremos libres que contenga una columna debe tocar por una arista del círculo tanto su puerto inferior como el superior. Se conservan los índices circulares de las aristas y de sus extremos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La numeración empieza en cero y usa sucesión con vuelta en 2r.

## Main results

* `Frame.rim_at`: Las dos incidencias circulares posibles en un puerto
* `Frame.both`: Cobertura de los dos puertos de todo enlace utilizado
-/

@[expose] public section

namespace Multiplicidad.Pareja

variable {r p i a : Nat} {L : Nat → Nat} {x y z : Site} (A : Frame r p L)

theorem Vertical.location (v : Vertical r p L x y) :
    x.1 = y.1 ∧ y.2 ≤ L x.1 ∧ (x.2+1=y.2 ∨ y.2+1=x.2) := by
  obtain ⟨k,j,_,_,hj,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := v
  · exact ⟨rfl,hj,Or.inl rfl⟩
  · exact ⟨rfl,hj.le,Or.inr rfl⟩

theorem Vertical.unique_port (v : Vertical r p L (port r L a) y)
    (w : Vertical r p L (port r L a) z) : y = z := by
  have t := port_level (r := r) (L := L) (a := a)
    (i := (port r L a).1) (j := (port r L a).2) rfl
  have h := v.location
  have k := w.location
  exact Prod.ext (by omega) (by omega)

theorem Frame.ring_spec : a ∈ A.ring ↔ a < 2*r ∧ rim r L a ∈ A.E := by
  simp [Frame.ring]

theorem Frame.rim_at (e : s(port r L a,y) ∈ A.E) (h : Ring r L (port r L a) y) :
    (a ∈ A.ring ∧ port r L (succAt r a) = y) ∨
    ∃ b ∈ A.ring, succAt r b = a ∧ port r L b = y := by
  obtain ⟨b,c,t,eq,rfl⟩ := h
  have q := port_inj A.pos eq
  subst b
  rcases t.forward with d|d
  · subst c
    exact Or.inl ⟨A.ring_spec.mpr ⟨t.1,e⟩,rfl⟩
  · refine Or.inr ⟨c,A.ring_spec.mpr ⟨t.2.1,?_⟩,d,rfl⟩
    rwa [rim,d,Sym2.eq_swap]

def Frame.ends := A.ring ∪ A.ring.image (succAt r)

theorem Frame.meets (e : s(port r L a,y) ∈ A.E) (same : (port r L a).1 = y.1) :
    a ∈ A.ends := by
  obtain ⟨z,ne,u⟩ := A.onward e
  have h := (A.wire u).resolve_right (fun k => ne (k.unique_port (A.rail_edge e same)))
  rcases A.rim_at u h with t|⟨b,hb,eq,_⟩
  · exact Finset.mem_union.mpr (Or.inl t.1)
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨b,hb,eq⟩))

theorem Frame.both (hi : i ∈ A.used) : i ∈ A.ends ∧ r+i ∈ A.ends := by
  have d := (A.live hi).2
  have n := A.pos i
  constructor
  · apply A.meets (y := (i,1))
    · rw [port_first L d]
      exact A.all_rails hi n
    · rw [port_first L d]
  · apply A.meets (y := (i,L i-1))
    · rw [port_second,Sym2.eq_swap]
      have h := A.all_rails hi (show L i-1 < L i by omega)
      rwa [rail,Nat.sub_add_cancel n] at h
    · rw [port_second]

end Multiplicidad.Pareja
