/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RamasMoore

/-!
# Separación de ramas por la cintura

En un grafo simple finito de cintura al menos g, dos trazas
con los mismos extremos y tamaños de suma menor que g tienen
las mismas aristas. Se aplica a dos ramas de profundidad k del
mismo centro para 2(k+1)<g y a las dos mitades de una arista
para 2k+1<g. No se presupone que el grafo sea regular.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Separación por adición de trazas módulo dos para los dos recuentos de Moore.

## Main results

* `agree`: Coincidencia de trazas cortas con extremos fijos.
* `disjoint_spokes`: Dos ramas de vecinos distintos no tienen extremos comunes.
* `disjoint_halves`: Las dos mitades alrededor de la arista son disjuntas.
-/

@[expose] public section

namespace Multiplicidad.Moore

open SimpleGraph Multiplicidad.Tramos
open scoped ENat symmDiff

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {g k : Nat} {u v w x : V}

omit [DecidableRel G.Adj] in
theorem agree (gir : (g : ℕ∞) ≤ G.egirth) {A B : Finset (Sym2 V)}
    (p : Trace G u v A) (q : Trace G u v B) (d : A.card+B.card < g)
    {e : Sym2 V} (he : e ∈ A) : e ∈ B := by
  by_contra miss
  have nz : (A ∆ B).Nonempty := ⟨e,Finset.mem_symmDiff.mpr (Or.inl ⟨he,miss⟩)⟩
  exact Nat.not_lt_of_ge ((closed_cost gir (p.join q.symm) nz).trans (diff_size _ _)) d

theorem traced_away (gir : (g : ℕ∞) ≤ G.egirth) (e : G.Adj u v) (d : k+1 < g)
    (h : x ∈ branch G k u v) :
    ∃ T : Finset (Sym2 V), Trace G v x T ∧ T.card ≤ k ∧ ∀ z, s(u,z) ∉ T := by
  obtain ⟨T,ht,t,vertices⟩ := traced h
  exact ⟨T,ht,t,fun z hit => no_return gir e d (vertices _ hit u (by simp))⟩

theorem disjoint_spokes (gir : (g : ℕ∞) ≤ G.egirth) (e : G.Adj u v) (f : G.Adj u w)
    (ne : v ≠ w) (small : 2*(k+1) < g) :
    Disjoint (branch G k u v) (branch G k u w) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨A,p,a,i⟩ := traced_away gir e (by omega) hx
  obtain ⟨B,q,b,j⟩ := traced_away gir f (by omega) hy
  have eq := agree gir ((edge_trace e).join p) ((edge_trace f).join q)
  have size : ({s(u,v)} ∆ A).card+({s(u,w)} ∆ B).card < g := by
    have d := diff_size ({s(u,v)} : Finset (Sym2 V)) A
    have l := diff_size ({s(u,w)} : Finset (Sym2 V)) B
    rw [Finset.card_singleton] at d l
    omega
  have hit := eq size (e := s(u,v)) (by simp [Finset.mem_symmDiff,i])
  have neq : s(u,v) ≠ s(u,w) := by
    intro h
    rcases Sym2.eq_iff.mp h with h|h
    · exact ne h.2
    exact f.ne h.1
  simp [Finset.mem_symmDiff,neq,j] at hit

theorem disjoint_halves (gir : (g : ℕ∞) ≤ G.egirth) (e : G.Adj u v) (small : 2*k+1 < g) :
    Disjoint (branch G k u v) (branch G k v u) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨A,p,a,i⟩ := traced_away gir e (by omega) hx
  obtain ⟨B,q,b,j⟩ := traced_away gir e.symm (by omega) hy
  have size : ({s(u,v)} ∆ A).card+B.card < g := by
    have d := diff_size ({s(u,v)} : Finset (Sym2 V)) A
    rw [Finset.card_singleton] at d
    omega
  have hit := agree gir ((edge_trace e).join p) q size (e := s(u,v))
    (by simp [Finset.mem_symmDiff,i])
  exact j u (by rwa [Sym2.eq_swap])

end Multiplicidad.Moore
