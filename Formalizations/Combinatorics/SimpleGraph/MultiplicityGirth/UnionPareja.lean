/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.MinimosPareja

/-!
# Los mismos mínimos cuando el grafo es la unión exacta de las dos filas

El conjunto de todos los órdenes factibles para dos caminos con extremos comunes o dos ciclos hamiltonianos se conserva al exigir que las aristas sean la unión exacta de los dos recorridos. Al pasar al subgrafo generado por sus aristas se preservan recorridos, orden, distinción por aristas y cota inferior de cintura.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Con g≥3 se obtienen las caracterizaciones de N y C como mínimos de los conjuntos definidos por unión exacta del manuscrito.

## Main results

* `path_sets`: Igualdad de conjuntos factibles para caminos
* `cycle_sets`: Igualdad de conjuntos factibles para ciclos
* `union_minima`: Caracterización de ambos mínimos por unión exacta
-/

@[expose] public section

namespace Multiplicidad.Pareja

open SimpleGraph Multiplicidad.Montaje
open scoped ENat Classical

variable {V : Type} {G : SimpleGraph V} {u v w z : V} {g : Nat}

theorem restrict_pair (P : G.Walk u v) (Q : G.Walk w z) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet = P.edgeSet ∪ Q.edgeSet := by
  let S := P.edgeSet ∪ Q.edgeSet
  have sub : S ⊆ G.edgeSet := Set.union_subset P.edgeSet_subset_edgeSet Q.edgeSet_subset_edgeSet
  refine ⟨fromEdgeSet S,fun _ _ h => sub h.1,?_⟩
  ext e
  rw [edgeSet_fromEdgeSet]
  exact ⟨fun h => h.1,fun h => ⟨h,G.not_isDiag_of_mem_edgeSet (sub h)⟩⟩

def pathUnions (g : Nat) : Set Nat := { n | ∃ (V : Type) (_ : Finite V) (_ : DecidableEq V)
    (G : SimpleGraph V) (a b : V) (P Q : G.Walk a b),
    Nat.card V = n ∧ a ≠ b ∧ (g : ℕ∞) ≤ G.egirth ∧ P.IsHamiltonian ∧ Q.IsHamiltonian ∧
    P.edges.toFinset ≠ Q.edges.toFinset ∧ G.edgeSet = P.edgeSet ∪ Q.edgeSet }

def cycleUnions (g : Nat) : Set Nat := { n | ∃ (V : Type) (_ : Finite V) (_ : DecidableEq V)
    (G : SimpleGraph V) (a b : V) (P : G.Walk a a) (Q : G.Walk b b),
    Nat.card V = n ∧ (g : ℕ∞) ≤ G.egirth ∧ P.IsHamiltonianCycle ∧ Q.IsHamiltonianCycle ∧
    P.edges.toFinset ≠ Q.edges.toFinset ∧ G.edgeSet = P.edgeSet ∪ Q.edgeSet }

theorem path_sets (g : Nat) : feasible 2 g = pathUnions g := by
  ext n
  constructor
  · rintro ⟨W,fin,dec,H,a,b,P,size,ab,gir,hp,inj⟩
    obtain ⟨K,sub,eq⟩ := restrict_pair (P 0) (P 1)
    have h0 : ∀ e, e ∈ (P 0).edges → e ∈ K.edgeSet := by
      intro e h
      rw [eq]
      exact Or.inl h
    have h1 : ∀ e, e ∈ (P 1).edges → e ∈ K.edgeSet := by
      intro e h
      rw [eq]
      exact Or.inr h
    refine ⟨W,fin,dec,K,a,b,(P 0).transfer K h0,(P 1).transfer K h1,size,ab,
      gir.trans (egirth_anti sub),?_,?_,?_,?_⟩
    · simpa only [Walk.isHamiltonian_transfer] using hp 0
    · simpa only [Walk.isHamiltonian_transfer] using hp 1
    · rw [Walk.edges_transfer,Walk.edges_transfer]
      exact inj.ne (by decide : (0 : Fin 2) ≠ 1)
    · rwa [Walk.edgeSet_transfer,Walk.edgeSet_transfer]
  · rintro ⟨W,fin,dec,H,a,b,P,Q,size,ab,gir,hp,hq,ne,_⟩
    let T (i : Fin 2) := if i=0 then P else Q
    refine ⟨W,fin,dec,H,a,b,T,size,ab,gir,?_,?_⟩
    · intro i
      unfold T
      split <;> assumption
    · intro i j h
      by_cases d : i=0
      · by_cases e : j=0
        · exact d.trans e.symm
        · exact False.elim (ne (by simpa [T,d,e] using h))
      · by_cases e : j=0
        · exact False.elim (ne (by simpa [T,d,e] using h.symm))
        · omega

theorem cycle_sets (g : Nat) : cyclic g = cycleUnions g := by
  ext n
  constructor
  · rintro ⟨W,fin,dec,H,a,b,P,Q,size,gir,hp,hq,ne⟩
    obtain ⟨K,sub,eq⟩ := restrict_pair P Q
    have h0 : ∀ e, e ∈ P.edges → e ∈ K.edgeSet := by
      intro e h
      rw [eq]
      exact Or.inl h
    have h1 : ∀ e, e ∈ Q.edges → e ∈ K.edgeSet := by
      intro e h
      rw [eq]
      exact Or.inr h
    refine ⟨W,fin,dec,K,a,b,P.transfer K h0,Q.transfer K h1,size,
      gir.trans (egirth_anti sub),?_,?_,?_,?_⟩
    · simpa only [Walk.isHamiltonianCycle_transfer] using hp
    · simpa only [Walk.isHamiltonianCycle_transfer] using hq
    · rwa [Walk.edges_transfer,Walk.edges_transfer]
    · rwa [Walk.edgeSet_transfer,Walk.edgeSet_transfer]
  · rintro ⟨W,fin,dec,H,a,b,P,Q,size,gir,hp,hq,ne,_⟩
    exact ⟨W,fin,dec,H,a,b,P,Q,size,gir,hp,hq,ne⟩

theorem union_minima (hg : 3 ≤ g) :
    IsLeast (pathUnions g) (N g) ∧ IsLeast (cycleUnions g) (C g) := by
  rw [← path_sets,← cycle_sets,N_exact hg,C_exact hg]
  exact ⟨paths_least hg,cycles_least hg⟩

end Multiplicidad.Pareja
