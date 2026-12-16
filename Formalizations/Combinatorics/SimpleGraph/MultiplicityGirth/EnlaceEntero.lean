/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AristasTablero
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.IndicesTablero

/-!
# Una sola arista obliga a recorrer todo el enlace

En el interior de una columna del tablero solo hay dos continuaciones verticales. La regla de continuación sin retroceso fuerza la presencia simultánea de aristas verticales consecutivas, y por inducción de toda la columna si alguna está activa. Se respeta la omisión de la columna cero cuando p vale uno.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La prueba no exige conexidad del conjunto de aristas seleccionado.

## Main results

* `Frame.strand`: Toda arista vertical presente equivale a la de altura cero
* `Frame.live`: Rango de los enlaces utilizados
* `Frame.all_rails`: Presencia íntegra de cada enlace utilizado
-/

@[expose] public section

namespace Multiplicidad.Pareja

variable {r p i j : Nat} {L : Nat → Nat} {x y : Site} (A : Frame r p L)

def Frame.used := (Finset.range r).filter (fun i => rail i 0 ∈ A.E)

def Frame.ring := (Finset.range (2*r)).filter (fun a => rim r L a ∈ A.E)

theorem Frame.rail_edge (e : s(x,y) ∈ A.E) (same : x.1 = y.1) : Vertical r p L x y := by
  rcases A.wire e with ⟨a,b,t,rfl,rfl⟩|u
  · rw [port_column,port_column] at same
    exact False.elim (t.columns A.size same)
  exact u

theorem Frame.interior (lo : 0 < j) (hi : j < L i) (e : s((i,j),y) ∈ A.E) :
    y = (i,j-1) ∨ y = (i,j+1) := by
  rcases A.wire e with ⟨a,b,t,h,_⟩|⟨k,l,_,_,_,v⟩
  · have := port_level h
    omega
  · rcases v with ⟨h,rfl⟩|⟨h,rfl⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Or.inr rfl
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Or.inl (by simp)

theorem Frame.neighbor (h : j+1 < L i) :
    rail i j ∈ A.E ↔ rail i (j+1) ∈ A.E := by
  constructor
  · intro e
    unfold rail at e
    rw [Sym2.eq_swap] at e
    obtain ⟨z,ne,u⟩ := A.onward e
    have d := A.interior (by omega) h u
    simp only [Nat.add_sub_cancel] at d
    rw [d.resolve_left ne] at u
    exact u
  · intro e
    obtain ⟨z,ne,u⟩ := A.onward e
    have d := (A.interior (by omega) h u).resolve_right ne
    rw [d,Nat.add_sub_cancel,Sym2.eq_swap] at u
    exact u

theorem Frame.strand (hj : j < L i) : rail i j ∈ A.E ↔ rail i 0 ∈ A.E := by
  induction j with
  | zero => rfl
  | succ j ih => exact (A.neighbor hj).symm.trans (ih (by omega))

theorem Frame.used_of_vertical (e : s(x,y) ∈ A.E) (h : Vertical r p L x y) :
    x.1 ∈ A.used := by
  obtain ⟨i,j,_,hi,hj,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,(A.strand hj).mp e⟩
  rw [Sym2.eq_swap] at e
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,(A.strand hj).mp e⟩

theorem Frame.live (hi : i ∈ A.used) : p ≤ i ∧ i < r := by
  obtain ⟨h,e⟩ := Finset.mem_filter.mp hi
  obtain ⟨k,j,hp,_,_,q⟩ := A.rail_edge e rfl
  have eq : i = k := by
    rcases q with a|a <;> exact (Prod.mk.inj a.1).1
  exact ⟨eq ▸ hp,Finset.mem_range.mp h⟩

theorem Frame.all_rails (hi : i ∈ A.used) (hj : j < L i) : rail i j ∈ A.E :=
  (A.strand hj).mpr (Finset.mem_filter.mp hi).2

end Multiplicidad.Pareja
