/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SeparacionTramos

/-!
# Ramas sin retroceso y trazas de longitud acotada

Para una arista orientada u→v de un grafo simple finito se toma
la rama de profundidad k desde v con primer paso distinto de v→u y
sin retroceder después. Todo extremo tiene una traza módulo dos de
tamaño a lo sumo k dentro de la rama. Para cintura al menos g y
k+1<g no se alcanza u en esa rama. No se precisa regularidad.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Primer paso del recuento elemental de Moore para el teorema principal.

## Main results

* `traced`: Existencia de una traza acotada dentro de cada rama.
* `no_return`: La rama excluye el vértice de partida si k+1<g.
-/

@[expose] public section

namespace Multiplicidad.Moore

open SimpleGraph Multiplicidad.Tramos Multiplicidad.Betti
open scoped ENat symmDiff

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {g k : Nat} {u v w x : V}

def branch (G : SimpleGraph V) [DecidableRel G.Adj] : Nat → V → V → Finset V
  | 0, _, v => {v}
  | k+1, u, v => insert v (((G.neighborFinset v).erase u).biUnion (branch G k v))

theorem mem_step : x ∈ branch G (k+1) u v ↔
    x = v ∨ ∃ w, w ≠ u ∧ G.Adj v w ∧ x ∈ branch G k v w := by
  simp [branch,Finset.mem_biUnion,and_assoc]

theorem root_in (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) (u v : V) :
    v ∈ branch G k u v := by
  cases k <;> simp [branch]

omit [Fintype V] [DecidableRel G.Adj] in
theorem edge_trace (e : G.Adj u v) : Trace G u v {s(u,v)} := by
  refine ⟨?_,?_⟩
  · intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact e
  intro z
  rw [Finset.sum_singleton,pulse_pair z e.ne]

theorem traced (h : x ∈ branch G k u v) :
    ∃ T : Finset (Sym2 V), Trace G v x T ∧ T.card ≤ k ∧
      ∀ e ∈ T, ∀ z ∈ e, z ∈ branch G k u v := by
  induction k generalizing u v with
  | zero =>
    simp [branch] at h
    subst x
    exact ⟨∅,⟨by simp,by simp [ZModModule.add_self]⟩,by simp,by simp⟩
  | succ k ih =>
    rcases mem_step.mp h with rfl|⟨w,ne,adj,hw⟩
    · exact ⟨∅,⟨by simp,by simp [ZModModule.add_self]⟩,by simp,by simp⟩
    obtain ⟨T,ht,d,vertices⟩ := ih hw
    have sub : branch G k v w ⊆ branch G (k+1) u v :=
      fun _ h => mem_step.mpr (Or.inr ⟨w,ne,adj,h⟩)
    refine ⟨_,(edge_trace adj).join ht,?_,?_⟩
    · exact (diff_size _ _).trans (by rw [Finset.card_singleton]; omega)
    intro e he z hz
    rcases Finset.mem_symmDiff.mp he with ⟨p,_⟩|⟨p,_⟩
    · rw [Finset.mem_singleton.mp p] at hz
      rcases Sym2.mem_iff.mp hz with rfl|rfl
      · exact root_in _ _ _ _
      · exact sub (root_in _ _ _ _)
    · exact sub (vertices _ p z hz)

theorem no_return (gir : (g : ℕ∞) ≤ G.egirth) (e : G.Adj u v) (small : k+1 < g) :
    u ∉ branch G k u v := by
  induction k generalizing u v with
  | zero => simpa [branch] using e.ne
  | succ k ih =>
    intro h
    rcases mem_step.mp h with eq|⟨w,ne,adj,hw⟩
    · exact e.ne eq
    obtain ⟨T,ht,d,vertices⟩ := traced hw
    have fresh : s(u,v) ∉ T :=
      fun h => ih adj (by omega) (vertices _ h v (by simp))
    have diff : s(u,v) ≠ s(v,w) := by
      intro q
      rcases Sym2.eq_iff.mp q with q|q
      · exact e.ne q.1
      · exact ne q.1.symm
    have nz : ({s(u,v)} ∆ ({s(v,w)} ∆ T) : Finset (Sym2 V)).Nonempty := by
      refine ⟨s(u,v),?_⟩
      simp [Finset.mem_symmDiff,diff,fresh]
    have low := closed_cost gir ((edge_trace e).join ((edge_trace adj).join ht)) nz
    have b := diff_size ({s(v,w)} : Finset (Sym2 V)) T
    have a := diff_size ({s(u,v)} : Finset (Sym2 V)) ({s(v,w)} ∆ T)
    rw [Finset.card_singleton] at a b
    omega

end Multiplicidad.Moore
