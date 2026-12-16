/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.GradosNucleo
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RestriccionesGrafo
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CuotaPar

/-!
# Supresión de cadenas de grado dos por identificación de sus aristas

Una cadena es la clase de aristas generada al emparejar las incidencias de cada vértice de grado dos. La paridad obliga a que un conjunto par de aristas incluya juntas o excluya juntas las dos incidencias. Por eso cada ciclo simple del grafo es una unión de cadenas completas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La definición conserva por separado cadenas paralelas y admite que ambos extremos vuelvan al mismo vértice. No se suponen acotadas las longitudes de las cadenas.

## Main results

* `chain_onto`: Toda clase tiene un representante de arista presente
* `two_together`: Las aristas en un vértice de grado dos se toman simultáneamente
* `cycle_constant`: El indicador de cada ciclo simple es constante por cadena
-/

@[expose] public section

namespace Multiplicidad.Ciclos

open SimpleGraph Multiplicidad.Betti Multiplicidad.Paridad Multiplicidad.Cuota
open Multiplicidad.Nucleos
open scoped ENat Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}

def joint (G : SimpleGraph V) (e f : G.edgeSet) : Prop :=
  ∃ x, G.degree x = 2 ∧ x ∈ e.val ∧ x ∈ f.val

def Chain (G : SimpleGraph V) := Quot (joint G)

def chain (e : G.edgeSet) : Chain G := Quot.mk _ e

theorem chain_onto (G : SimpleGraph V) : Function.Surjective (chain (G := G)) :=
  fun i => Quot.exists_rep i

theorem same_chain {e f : G.edgeSet} (h : joint G e f) : chain e = chain f :=
  Quot.sound h

variable [DecidableEq V] {e f : G.edgeSet} {T : Finset (Sym2 V)}

theorem two_together (sub : ∀ a ∈ T, a ∈ G.edgeSet) (even : EvenEdges T)
    (h : joint G e f) (he : e.val ∈ T) : f.val ∈ T := by
  obtain ⟨x,deg,ue,uf⟩ := h
  have incl : Cuota.star T x ⊆ G.incidenceFinset x := by
    intro i hi
    have z := Finset.mem_filter.mp hi
    exact mem_incidenceFinset.mpr ⟨sub _ z.1,z.2⟩
  have low : 0 < (Cuota.star T x).card :=
    Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨he,ue⟩⟩
  have parity := even x
  rw [Saturacion.pulse_hits,hits] at parity
  have big : 2 ≤ (Cuota.star T x).card := by
    by_contra! hsmall
    rw [show (Cuota.star T x).card = 1 by omega,Nat.cast_one] at parity
    exact one_ne_zero parity
  have eq : Cuota.star T x = G.incidenceFinset x :=
    Finset.eq_of_subset_of_card_le incl (by rw [card_incidenceFinset_eq_degree,deg]; exact big)
  have pick : f.val ∈ Cuota.star T x := by
    rw [eq]
    exact mem_incidenceFinset.mpr ⟨f.property,uf⟩
  exact (Finset.mem_filter.mp pick).1

theorem even_constant (sub : ∀ a ∈ T, a ∈ G.edgeSet) (even : EvenEdges T)
    (h : chain e = chain f) : e.val ∈ T ↔ f.val ∈ T := by
  let μ : Chain G → Prop := Quot.lift (fun a : G.edgeSet => a.val ∈ T) (by
    intro i j hij
    apply propext
    obtain ⟨x,d,ui,uj⟩ := hij
    exact ⟨two_together sub even ⟨x,d,ui,uj⟩,two_together sub even ⟨x,d,uj,ui⟩⟩)
  exact iff_of_eq (congrArg μ h)

theorem cycle_constant (hb : 0 < betti G) {C : Finset G.edgeSet}
    (hc : C ∈ (graphCore G hb).cycles) (h : chain e = chain f) :
    e ∈ C ↔ f ∈ C := by
  obtain ⟨u,P,hp,rfl⟩ := (graph_cycles G hb).mp hc
  simp only [selectEdges,Finset.mem_filter,Finset.mem_univ,true_and]
  apply even_constant _ _ h
  · exact fun _ z => P.edges_subset_edgeSet (List.mem_toFinset.mp z)
  · intro x
    rw [trail_parity P hp.isCircuit.isTrail.edges_nodup,ZModModule.add_self]

end

end Multiplicidad.Ciclos
