/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.LongitudEnlaces
public import Mathlib.Tactic.Tauto

/-!
# Aristas del testigo con enlaces antipodales

Los puertos numerados i y r+i son los extremos de la columna i.
Cada enlace vivo recorre la columna entre esos puertos, y los
consecutivos del círculo de 2r puertos se unen en ambas direcciones.
Cuando p=1 se omite la columna 0 como enlace. Se trata de la relación
ambiente sobre pares de naturales. El conjunto finito de vértices se
obtiene de las listas de recorridos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Coordenadas y adyacencias básicas de la construcción de la pareja.

## Main results

* `port_second`: Coordenadas del segundo puerto por columna.
* `Wire.symm`: Simetría de la relación de aristas del testigo.
* `horizontal`: Toda pareja consecutiva de puertos está unida.
-/

@[expose] public section

namespace Multiplicidad.Pareja

abbrev Site := Nat × Nat

def port (r : Nat) (L : Nat → Nat) (a : Nat) : Site :=
  if a < r then (a,0) else (a-r,L (a-r))

def Next (r a b : Nat) : Prop :=
  a < 2*r ∧ b < 2*r ∧ (a+1=b ∨ b+1=a ∨ (a=0 ∧ b+1=2*r) ∨ (b=0 ∧ a+1=2*r))

def Ring (r : Nat) (L : Nat → Nat) (x y : Site) : Prop :=
  ∃ a b, Next r a b ∧ port r L a = x ∧ port r L b = y

def Vertical (r p : Nat) (L : Nat → Nat) (x y : Site) : Prop :=
  ∃ i j, p ≤ i ∧ i < r ∧ j < L i ∧
    ((x=(i,j) ∧ y=(i,j+1)) ∨ (x=(i,j+1) ∧ y=(i,j)))

def Wire (r p : Nat) (L : Nat → Nat) (x y : Site) : Prop :=
  Ring r L x y ∨ Vertical r p L x y

variable {g r i p a b : Nat} {L : Nat → Nat} {x y : Site}

theorem port_first (L : Nat → Nat) (hi : i < r) : port r L i = (i,0) := by
  simp [port,hi]

theorem port_second (r i : Nat) (L : Nat → Nat) : port r L (r+i) = (i,L i) := by
  simp [port]

theorem Next.symm (h : Next r a b) : Next r b a := by
  unfold Next at *
  omega

theorem Wire.symm (h : Wire r p L x y) : Wire r p L y x := by
  rcases h with ⟨a,b,t,rfl,rfl⟩|⟨i,j,hp,hi,hj,w⟩
  · exact Or.inl ⟨b,a,t.symm,rfl,rfl⟩
  refine Or.inr ⟨i,j,hp,hi,hj,?_⟩
  tauto

theorem horizontal (L : Nat → Nat) (p : Nat) (h : Next r a b) :
    Wire r p L (port r L a) (port r L b) := Or.inl ⟨_,_,h,rfl,rfl⟩

theorem vertical (hp : p ≤ i) (hi : i < r) (hj : a < L i) :
    Wire r p L (i,a) (i,a+1) := Or.inr ⟨i,a,hp,hi,hj,Or.inl ⟨rfl,rfl⟩⟩

end Multiplicidad.Pareja
