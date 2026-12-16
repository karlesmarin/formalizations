/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CircuitosTheta
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AristasTablero

/-!
# Todo subconjunto par no vacío de una theta contiene dos brazos enteros

La paridad de incidencias obliga a continuar la selección en cada vértice interior. En el primer polo se necesita al menos otro brazo diferente. En consecuencia el conjunto seleccionado contiene todas las aristas del circuito formado por dichos dos brazos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La afirmación se aplica a los subconjuntos de aristas del grafo concreto, sin suponer de antemano la descomposición de sus ciclos.

## Main results

* `whole`: Si aparece una arista de un brazo, aparece el brazo completo
* `pair_inside`: Extracción de un circuito de dos brazos dentro del conjunto par
-/

@[expose] public section

namespace Multiplicidad.Planar.Theta

open SimpleGraph Multiplicidad.Paridad

variable {b d j : Nat} {i a : Fin (b+1)} {y : Node b d}

theorem internal (pos : 0 < j) (small : j < d+2)
    (h : (net b d).Adj (pin d i j) y) :
    y = pin d i (j-1) ∨ y = pin d i (j+1) := by
  obtain ⟨a,k,hk,e⟩ := mem_net.mp (show s(pin d i j,y) ∈ (net b d).edgeSet from h)
  rcases Sym2.eq_iff.mp e with ⟨u,rfl⟩|⟨rfl,u⟩
  · have eq := congrArg level u
    rw [pin_level a hk.le,pin_level i small.le] at eq
    subst k
    rw [inner_inj pos small u]
    exact Or.inr rfl
  · have eq := congrArg level u
    rw [pin_level a hk,pin_level i small.le] at eq
    subst j
    rw [inner_inj pos small u]
    exact Or.inl (by simp)

theorem at_pole (h : (net b d).Adj (.inl false) y) :
    ∃ a : Fin (b+1), y = pin d a 1 := by
  obtain ⟨a,k,hk,e⟩ := mem_net.mp (show s(.inl false,y) ∈ (net b d).edgeSet from h)
  rcases Sym2.eq_iff.mp e with ⟨u,rfl⟩|⟨rfl,u⟩
  · have eq := congrArg level u
    rw [pin_level a hk.le] at eq
    change k = 0 at eq
    exact ⟨a,by rw [eq]⟩
  · have eq := congrArg level u
    rw [pin_level a hk] at eq
    change k+1 = 0 at eq
    omega

variable {T : Finset (Sym2 (Node b d))}
variable (sub : ∀ e ∈ T, e ∈ (net b d).edgeSet) (even : EvenEdges T)

include sub even in
theorem march (i : Fin (b+1)) (h : j+1 < d+2) :
    step d i j ∈ T ↔ step d i (j+1) ∈ T := by
  constructor
  · intro e
    unfold step at e
    rw [Sym2.eq_swap] at e
    obtain ⟨z,ne,u⟩ := Pareja.even_onward even e
    have t := internal (by omega) h (show (net b d).Adj (pin d i (j+1)) z from sub _ u)
    simp only [Nat.add_sub_cancel] at t
    rw [t.resolve_left ne] at u
    exact u
  · intro e
    obtain ⟨z,ne,u⟩ := Pareja.even_onward even e
    have t := internal (by omega) h (show (net b d).Adj (pin d i (j+1)) z from sub _ u)
    rw [t.resolve_right ne,Nat.add_sub_cancel,Sym2.eq_swap] at u
    exact u

include sub even in
theorem whole (i : Fin (b+1)) (hj : j < d+2) :
    step d i j ∈ T ↔ step d i 0 ∈ T := by
  induction j with
  | zero => rfl
  | succ k ih => exact (march sub even i hj).symm.trans (ih (by omega))

include sub even in
theorem pair_inside (nz : T.Nonempty) :
    ∃ i a : Fin (b+1), i ≠ a ∧ (rim d i a).edges.toFinset ⊆ T := by
  obtain ⟨e,he⟩ := nz
  obtain ⟨i,j,hj,rfl⟩ := mem_net.mp (sub e he)
  have f := (whole sub even i hj).mp he
  obtain ⟨z,ne,u⟩ := Pareja.even_onward even f
  obtain ⟨a,rfl⟩ := at_pole (show (net b d).Adj (.inl false) z from sub _ u)
  have diff : i ≠ a := by
    intro eq
    subst a
    exact ne rfl
  refine ⟨i,a,diff,?_⟩
  intro e h
  rcases rim_mem.mp (List.mem_toFinset.mp h) with t|t
  · obtain ⟨k,hk,rfl⟩ := arm_mem.mp t
    exact (whole sub even i hk).mpr f
  · obtain ⟨k,hk,rfl⟩ := arm_mem.mp t
    exact (whole sub even a hk).mpr u

end Multiplicidad.Planar.Theta
