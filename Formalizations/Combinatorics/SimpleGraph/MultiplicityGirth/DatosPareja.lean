/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AbrirCiclo
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CuotaVariable

/-!
# Datos comunes de dos caminos o dos ciclos hamiltonianos

Para dos caminos hamiltonianos de extremos comunes o dos ciclos
hamiltonianos, con conjuntos de aristas distintos, se obtiene un
par de filas completas con la misma cuota en cada vértice. Cada
fila tiene n−p aristas y no contiene un conjunto par no vacío
propio. La formulación no presupone que los ciclos partan del mismo
vértice ni que las aristas compartidas se recorran en el mismo sentido.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Interfaz común para traducir las dos nociones de admisibilidad de la pareja.

## Main results

* `Full.whole`: Minimalidad por inclusión de cualquier conjunto par no vacío de una fila.
* `Full.length`: Longitud exacta de cada fila.
* `duo_paths`: Datos de la pareja a partir de dos caminos.
* `duo_cycles`: Datos de la pareja a partir de dos ciclos.
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Cuota Multiplicidad.Paridad

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {p : Nat}

def Full (G : SimpleGraph V) (p : Nat) (A : Finset (Sym2 V)) : Prop :=
  (p=1 ∧ ∃ (u v : V) (P : G.Walk u v), P.IsHamiltonian ∧ A = P.edges.toFinset) ∨
  (p=0 ∧ ∃ (u : V) (P : G.Walk u u), P.IsHamiltonianCycle ∧ A = P.edges.toFinset)

structure Duo (G : SimpleGraph V) (p : Nat) where
  left : Finset (Sym2 V)
  right : Finset (Sym2 V)
  blue : Full G p left
  red : Full G p right
  same : ∀ x, hits left x = hits right x
  different : left ≠ right

variable {A B : Finset (Sym2 V)}

omit [Fintype V] in
theorem Full.bound (h : Full G p A) (x : V) : hits A x ≤ 2 := by
  rcases h with ⟨_,u,v,P,hp,rfl⟩|⟨_,u,P,hp,rfl⟩
  · have t := trail_degree P hp.isPath.isTrail.edges_nodup x
    rw [hp x] at t
    omega
  · exact (closed_rule P hp x).le

omit [Fintype V] in
theorem Full.included (h : Full G p A) : ∀ e ∈ A, e ∈ G.edgeSet := by
  rcases h with ⟨_,u,v,P,hp,rfl⟩|⟨_,u,P,hp,rfl⟩ <;>
    exact fun _ he => P.edges_subset_edgeSet (List.mem_toFinset.mp he)

omit [Fintype V] in
theorem Full.whole (h : Full G p A) (sub : B ⊆ A) (even : EvenEdges B)
    (nz : B.Nonempty) : B = A := by
  rcases h with ⟨_,u,v,P,hp,rfl⟩|⟨_,u,P,hp,rfl⟩
  · exact False.elim (path_no_even hp.isPath sub even nz)
  · exact cycle_even_all hp sub even nz

theorem Full.length (h : Full G p A) : A.card+p = Nat.card V := by
  rw [Nat.card_eq_fintype_card]
  rcases h with ⟨rfl,u,v,P,hp,rfl⟩|⟨rfl,u,P,hp,rfl⟩
  · rw [List.toFinset_card_of_nodup hp.isPath.isTrail.edges_nodup,Walk.length_edges,
      hp.length_eq]
    have := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨u⟩)
    omega
  · rw [List.toFinset_card_of_nodup hp.isCycle.isCircuit.isTrail.edges_nodup,
      Walk.length_edges,hp.length_eq,Nat.add_zero]

omit [Fintype V] in
theorem duo_paths {u v : V} {P Q : G.Walk u v} (hp : P.IsHamiltonian)
    (hq : Q.IsHamiltonian) (ne : P.edges.toFinset ≠ Q.edges.toFinset) :
    Nonempty (Duo G 1) := by
  refine ⟨⟨_,_,Or.inl ⟨rfl,u,v,P,hp,rfl⟩,Or.inl ⟨rfl,u,v,Q,hq,rfl⟩,?_,ne⟩⟩
  intro x
  have a := trail_degree P hp.isPath.isTrail.edges_nodup x
  have b := trail_degree Q hq.isPath.isTrail.edges_nodup x
  rw [hp x] at a
  rw [hq x] at b
  omega

omit [Fintype V] in
theorem duo_cycles {u v : V} {P : G.Walk u u} {Q : G.Walk v v}
    (hp : P.IsHamiltonianCycle) (hq : Q.IsHamiltonianCycle)
    (ne : P.edges.toFinset ≠ Q.edges.toFinset) : Nonempty (Duo G 0) := by
  exact ⟨⟨_,_,Or.inr ⟨rfl,u,P,hp,rfl⟩,Or.inr ⟨rfl,v,Q,hq,rfl⟩,
    fun x => (closed_rule P hp x).trans (closed_rule Q hq x).symm,ne⟩⟩

end Multiplicidad.Pareja
