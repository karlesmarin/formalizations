/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.NodosTheta
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tamaño y soporte de la theta como grafo simple

La theta subdividida con b+1 brazos de d+2 aristas se construye como SimpleGraph sobre dos polos y los pares de brazo y vértice interior. Se comprueba que todos los vértices son incidentes y se establece una biyección explícita que enumera las aristas sin duplicados.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La construcción incluye el caso degenerado de un solo brazo. La agudeza del coste se estudiará cuando haya al menos dos.

## Main results

* `number_bij`: Biyectividad de la numeración de aristas
* `edge_count`: Cardinal de aristas
* `node_count`: Cardinal de vértices incidentes
-/

@[expose] public section

namespace Multiplicidad.Planar.Theta

open SimpleGraph

variable {b d j : Nat} {i : Fin (b+1)}

def net (b d : Nat) : SimpleGraph (Node b d) :=
  fromEdgeSet {e | ∃ (i : Fin (b+1)) (j : Nat), j < d+2 ∧ step d i j = e}

theorem mem_net {e : Sym2 (Node b d)} :
    e ∈ (net b d).edgeSet ↔ ∃ (i : Fin (b+1)) (j : Nat), j < d+2 ∧ step d i j = e := by
  rw [net,edgeSet_fromEdgeSet]
  constructor
  · exact fun h => h.1
  · rintro ⟨i,j,hj,rfl⟩
    exact ⟨⟨i,j,hj,rfl⟩,fun h => step_ne i hj h⟩

theorem beside (i : Fin (b+1)) (hj : j < d+2) :
    (net b d).Adj (pin d i j) (pin d i (j+1)) :=
  mem_net.mpr ⟨i,j,hj,rfl⟩

def number (b d : Nat) (x : Fin (b+1) × Fin (d+2)) : (net b d).edgeSet :=
  ⟨step d x.1 x.2.val,mem_net.mpr ⟨x.1,x.2.val,x.2.isLt,rfl⟩⟩

theorem number_bij (b d : Nat) : Function.Bijective (number b d) := by
  constructor
  · intro x y h
    obtain ⟨a,k⟩ := step_eq x.2.isLt y.2.isLt (congrArg Subtype.val h)
    exact Prod.ext a (Fin.ext k)
  · rintro ⟨e,he⟩
    obtain ⟨i,j,hj,rfl⟩ := mem_net.mp he
    exact ⟨(i,⟨j,hj⟩),rfl⟩

theorem edge_count (b d : Nat) : Nat.card (net b d).edgeSet = (b+1)*(d+2) := by
  have t := Nat.card_congr (Equiv.ofBijective _ (number_bij b d))
  rwa [Nat.card_prod,Nat.card_fin,Nat.card_fin,eq_comm] at t

theorem all_pins (x : Node b d) : ∃ (i : Fin (b+1)) (j : Nat), j ≤ d+2 ∧ pin d i j = x := by
  rcases x with (v|⟨i,j⟩)
  · cases v
    · exact ⟨0,0,Nat.zero_le _,rfl⟩
    · exact ⟨0,d+2,le_rfl,last_pin d 0⟩
  exact ⟨i,j.val+1,by omega,mid_pin i j⟩

theorem full_support (b d : Nat) : (net b d).support = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i,j,h,rfl⟩ := all_pins x
  rcases h.eq_or_lt with e|e
  · rw [e]
    exact (beside i (show d+1 < d+2 by omega)).mem_support_right
  exact (beside i e).mem_support_left

theorem node_count (b d : Nat) :
    Nat.card (net b d).support = 2+(b+1)*(d+1) := by
  rw [full_support,Nat.card_eq_fintype_card]
  simp [Node]

end Multiplicidad.Planar.Theta
