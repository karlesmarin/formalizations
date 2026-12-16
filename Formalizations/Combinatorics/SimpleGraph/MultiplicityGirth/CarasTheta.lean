/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CircuitosTheta
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.BrazosTheta
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CostePlanar

/-!
# Caras, Euler y rango de la theta subdividida

Para b≥1 se construye un dibujo combinatorio de la theta con b+1 brazos. La cara i recorre el brazo i y regresa por el siguiente. El nivel y el índice del brazo determinan la cara a cada lado. Se demuestra la identidad de Euler y se calcula el número de Betti a partir del soporte y de la conexidad.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La estructura Drawing se produce a partir del grafo. Cada cara usa un circuito sin aristas repetidas.

## Main results

* `face_pair`: Caras incidentes a los dos lados de una arista
* `rank`: Cálculo del rango de la theta con brazos subdivididos
* `euler`: Identidad de Euler para el dibujo
* `has_drawing`: Existencia del dibujo sin datos faciales como premisas
-/

@[expose] public section

namespace Multiplicidad.Planar.Theta

open SimpleGraph Multiplicidad.Betti
open scoped Classical
noncomputable section

variable {b d j : Nat} {i a : Fin (b+1)}

def indexOf (e : Sym2 (Node b d)) : Fin (b+1) :=
  if h : e ∈ (net b d).edgeSet then (mem_net.mp h).choose else 0

def facing (x y : Node b d) : Fin (b+1) :=
  if level x < level y then indexOf s(x,y) else (finRotate (b+1)).symm (indexOf s(x,y))

theorem arm_index {e : Sym2 (Node b d)} (h : e ∈ (arm d i).edges) : indexOf e = i := by
  have he := (arm d i).edges_subset_edgeSet h
  rw [indexOf,dite_eq_left he]
  obtain ⟨k,hk,eq⟩ := (mem_net.mp he).choose_spec
  obtain ⟨j,hj,t⟩ := arm_mem.mp h
  exact (step_eq hk hj (eq.trans t.symm)).1

theorem separate_levels {x y : Node b d} (h : s(x,y) ∈ (arm d i).edges) :
    level x ≠ level y := by
  obtain ⟨j,hj,t⟩ := arm_mem.mp h
  rcases Sym2.eq_iff.mp t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rw [pin_level i hj.le,pin_level i hj] <;> omega

theorem face_pair {x y : Node b d} (h : s(x,y) ∈ (arm d i).edges) :
    (facing x y = i ∨ facing y x = i) ∧
    (facing x y = (finRotate (b+1)).symm i ∨ facing y x = (finRotate (b+1)).symm i) := by
  have ne := separate_levels h
  have a := arm_index h
  have b : indexOf s(y,x) = i := by rwa [Sym2.eq_swap]
  unfold facing
  rw [a,b]
  rcases lt_or_gt_of_ne ne with t|t
  · rw [ite_eq_left t,ite_eq_right t.not_gt]
    exact ⟨Or.inl rfl,Or.inr rfl⟩
  rw [ite_eq_left t,ite_eq_right t.not_gt]
  exact ⟨Or.inr rfl,Or.inl rfl⟩

theorem rank (b d : Nat) : betti (net b d) = b := by
  rw [betti,edge_count,one_component,node_count]
  simp only [Nat.mul_add,Nat.add_mul,one_mul,mul_one]
  omega

theorem euler (b d : Nat) :
    Nat.card (net b d).support + Fintype.card (Fin (b+1)) =
      Nat.card (net b d).edgeSet + 2 * components (net b d) := by
  rw [components,one_component,edge_count,node_count,Fintype.card_fin]
  simp only [Nat.mul_add,Nat.add_mul,one_mul,mul_one]
  omega

def drawing (d : Nat) (hb : 1 ≤ b) : Drawing (net b d) (Fin (b+1)) where
  start _ := .inl false
  rim i := Theta.rim d i (finRotate (b+1) i)
  circuit i := circuit d (next_distinct hb i)
  left x y _ := facing x y
  side i x y _ h := by
    rcases rim_mem.mp h with u|u
    · exact (face_pair u).1
    simpa using (face_pair u).2
  euler := euler b d

theorem has_drawing (d : Nat) (hb : 1 ≤ b) :
    Nonempty (Drawing (net b d) (Fin (b+1))) := ⟨drawing d hb⟩

end

end Multiplicidad.Planar.Theta
