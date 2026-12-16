/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CinturaPar
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Abrir un ciclo hamiltoniano por cualquier arista elegida

La eliminación de una arista de un ciclo hamiltoniano da un
camino hamiltoniano y preserva las demás aristas. Se demuestra
también que un conjunto par no vacío de aristas no cabe en un
camino simple y que, si está dentro de un ciclo hamiltoniano, debe
ser el ciclo completo. Se trabaja con conjuntos de aristas, sin
exigir coincidencia de las orientaciones.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Puente entre las versiones de caminos y de ciclos para la cota inferior.

## Main results

* `open_cycle`: Camino hamiltoniano al abrir en una arista especificada.
* `path_no_even`: Un camino simple no contiene un conjunto par no vacío.
* `cycle_even_all`: Un conjunto par no vacío de un ciclo hamiltoniano ocupa todo el ciclo.
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Betti Multiplicidad.Paridad

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V}
variable {e : Sym2 V} {A : Finset (Sym2 V)}

omit [DecidableEq V] in
theorem split_edge {P : G.Walk u v} (h : e ∈ P.edges) :
    ∃ (a b : V) (Q : G.Walk u a) (R : G.Walk b v) (ab : G.Adj a b),
      e = s(a,b) ∧ P = Q.append (Walk.cons ab R) := by
  induction P with
  | nil => simp at h
  | @cons x y z xy P ih =>
    rw [Walk.edges_cons] at h
    rcases List.mem_cons.mp h with eq|hit
    · exact ⟨x,y,.nil,P,xy,eq,rfl⟩
    obtain ⟨a,b,Q,R,ab,f,rfl⟩ := ih hit
    exact ⟨a,b,.cons xy Q,R,ab,f,rfl⟩

theorem open_cycle {P : G.Walk u u} (hp : P.IsHamiltonianCycle) (h : e ∈ P.edges.toFinset) :
    ∃ (b a : V) (W : G.Walk b a), W.IsHamiltonian ∧ W.edges.toFinset = P.edges.toFinset.erase e := by
  obtain ⟨a,b,Q,R,ab,rfl,rfl⟩ := split_edge (List.mem_toFinset.mp h)
  refine ⟨b,a,R.append Q,?_,?_⟩
  · intro x
    have once := (Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.mp hp).2 x
    rw [Walk.tail_support_append,Walk.support_cons,List.tail_cons,List.count_append] at once
    rw [Walk.support_append,List.count_append,Nat.add_comm]
    exact once
  · have nd := hp.isCycle.isCircuit.isTrail.edges_nodup
    rw [Walk.edges_append,Walk.edges_cons,List.nodup_append,List.nodup_cons] at nd
    have q : s(a,b) ∉ Q.edges :=
      fun h => nd.2.2 _ h _ (List.mem_cons_self ..) rfl
    have t : s(a,b) ∉ R.edges := nd.2.1.1
    rw [Walk.edges_append,Walk.edges_append,Walk.edges_cons]
    ext f
    by_cases ne : f = s(a,b)
    · simp [ne,q,t]
    simp [ne,or_comm]

theorem path_no_even {P : G.Walk u v} (hp : P.IsPath) (sub : A ⊆ P.edges.toFinset)
    (even : EvenEdges A) (nz : A.Nonempty) : False := by
  induction P with
  | nil =>
    obtain ⟨e,he⟩ := nz
    simpa using sub he
  | @cons x y z xy P ih =>
    have nd := hp.support_nodup
    rw [Walk.support_cons,List.nodup_cons] at nd
    have outside (e : Sym2 V) (he : e ∈ P.edges) : x ∉ e :=
      fun hx => nd.1 (Walk.mem_support_of_mem_edges he hx)
    have split (e : Sym2 V) (he : e ∈ A) : e = s(x,y) ∨ e ∈ P.edges := by
      have h := List.mem_toFinset.mp (sub he)
      rwa [Walk.edges_cons,List.mem_cons] at h
    have absent : s(x,y) ∉ A := by
      intro hx
      have one := Finset.sum_eq_single_of_mem (s(x,y)) hx (f := pulse x) (by
        intro e he ne
        exact show pulse x e = 0 by simp [pulse,outside e ((split e he).resolve_left ne)])
      have zero := even x
      rw [one] at zero
      simp [pulse] at zero
    exact ih (Walk.IsPath.mk' nd.2)
      (fun e he => List.mem_toFinset.mpr ((split e he).resolve_left (fun h => absent (h ▸ he))))

theorem cycle_even_all {P : G.Walk u u} (hp : P.IsHamiltonianCycle)
    (sub : A ⊆ P.edges.toFinset) (even : EvenEdges A) (nz : A.Nonempty) :
    A = P.edges.toFinset := by
  apply Finset.Subset.antisymm sub
  intro e he
  by_contra miss
  obtain ⟨x,y,W,hw,eq⟩ := open_cycle hp he
  apply path_no_even hw.isPath _ even nz
  rw [eq]
  exact fun f hf => Finset.mem_erase.mpr ⟨fun h => miss (h ▸ hf),sub hf⟩

end Multiplicidad.Pareja
