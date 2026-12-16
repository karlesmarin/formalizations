/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Subdivision33
public import Batteries.Data.List.Lemmas

/-!
# Los interiores de las nueve cadenas tienen incidencia dos

En una subdivisión explícita de K₃,₃ se identifica la estrella de cada
polo con las tres aristas extremas correspondientes. Cada paso entre dos
aristas consecutivas de un camino transcurre por un interior cuya estrella
en la subdivisión es exactamente esa pareja. Pueden existir aristas
adicionales en el grafo ambiente, que se tratan como elecciones exteriores.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Derivación de los grados de la subdivisión desde caminos simples concretos.

## Main results

* `Grid.at_left`: Las tres aristas del polo izquierdo.
* `Grid.at_right`: Las tres aristas del polo derecho.
* `Grid.on_chain`: Pasos sucesivos por vértices de grado dos en la subdivisión.
-/

@[expose] public section

namespace Multiplicidad.Subdivision

open SimpleGraph Multiplicidad.Cuota
open scoped Classical
noncomputable section

variable {V : Type} {H : SimpleGraph V}

theorem successive {u v : V} (p : H.Walk u v) (np : p.edges.Nodup) :
    p.edges.IsChain (fun e f => e ≠ f ∧ ∃ x, x ∈ e ∧ x ∈ f) := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [Walk.edges_cons,List.nodup_cons] at np
    have tail := ih np.2
    rw [Walk.edges_cons]
    cases p with
    | nil => simp
    | @cons _ e _ h' p' =>
      rw [Walk.edges_cons,List.isChain_cons_cons]
      rw [Walk.edges_cons] at np
      have ne : s(a,b) ≠ s(b,e) := fun eq => np.1 (List.mem_cons.mpr (Or.inl eq))
      exact ⟨⟨ne,b,by simp,by simp⟩,tail⟩

variable [DecidableEq V]

theorem Grid.at_left (D : Grid H) (i : Fin 3) :
    Cuota.star D.used (D.left i) = Finset.univ.image (D.first i) := by
  ext e
  rw [Cuota.star,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨mem,hx⟩
    obtain ⟨a,b,ha⟩ := (D.mem_used e).mp mem
    have inside := Walk.mem_support_of_mem_edges
      (p := D.way a b) (List.mem_toFinset.mp ha) hx
    obtain rfl := D.left_only a b i inside
    exact ⟨b,Finset.mem_univ _,(D.at_pole _ b _ (Or.inl rfl)).unique (D.first_mem _ b) ⟨ha,hx⟩⟩
  · rintro ⟨j,_,rfl⟩
    exact ⟨(D.mem_used _).mpr ⟨i,j,(D.first_mem i j).1⟩,(D.first_mem i j).2⟩

theorem Grid.at_right (D : Grid H) (j : Fin 3) :
    Cuota.star D.used (D.right j) = Finset.univ.image (fun i => D.last i j) := by
  ext e
  rw [Cuota.star,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨mem,hx⟩
    obtain ⟨a,b,ha⟩ := (D.mem_used e).mp mem
    have inside := Walk.mem_support_of_mem_edges
      (p := D.way a b) (List.mem_toFinset.mp ha) hx
    obtain rfl := D.right_only a b j inside
    exact ⟨a,Finset.mem_univ _,(D.at_pole a _ _ (Or.inr rfl)).unique (D.last_mem a _) ⟨ha,hx⟩⟩
  · rintro ⟨i,_,rfl⟩
    exact ⟨(D.mem_used _).mpr ⟨i,j,(D.last_mem i j).1⟩,(D.last_mem i j).2⟩

theorem Grid.middle (D : Grid H) {e f : Sym2 V} {i j : Fin 3} {x : V}
    (a : e ∈ D.line i j) (b : f ∈ D.line i j) (ne : e ≠ f) (ex : x ∈ e) (fx : x ∈ f) :
    Cuota.star D.used x = {e,f} := by
  have int : ¬ (x = D.left i ∨ x = D.right j) := fun h =>
    ne ((D.at_pole i j x h).unique ⟨a,ex⟩ ⟨b,fx⟩)
  have support := Walk.mem_support_of_mem_edges (p := D.way i j) (List.mem_toFinset.mp a) ex
  have sub : Cuota.star D.used x ⊆ Cuota.star (D.line i j) x := by
    intro w hw
    obtain ⟨hm,hx⟩ := Finset.mem_filter.mp hw
    obtain ⟨k,l,mem⟩ := (D.mem_used w).mp hm
    have support' := Walk.mem_support_of_mem_edges
      (p := D.way k l) (List.mem_toFinset.mp mem) hx
    obtain ⟨rfl,rfl⟩ := D.private_inside i j k l x support support'
      (fun he => int (Or.inl he)) (fun he => int (Or.inr he))
    exact Finset.mem_filter.mpr ⟨mem,hx⟩
  have small : (Cuota.star (D.line i j) x).card ≤ 2 := by
    change hits (D.way i j).edges.toFinset x ≤ 2
    have degree := trail_degree (D.way i j) (D.simple i j).isTrail.edges_nodup x
    have cap := List.nodup_iff_count_le_one.mp (D.simple i j).support_nodup x
    omega
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl|h
    · exact Finset.mem_filter.mpr ⟨(D.mem_used _).mpr ⟨i,j,a⟩,ex⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_filter.mpr ⟨(D.mem_used _).mpr ⟨i,j,b⟩,fx⟩
  · exact (Finset.card_le_card sub).trans (small.trans (by simp [ne]))

def Link (E : Finset (Sym2 V)) (e f : Sym2 V) : Prop :=
  e ≠ f ∧ ∃ x, Cuota.star E x = {e,f}

theorem Grid.on_chain (D : Grid H) (i j : Fin 3) :
    (D.way i j).edges.IsChain (Link D.used) := by
  apply List.isChain_iff_getElem.mpr
  intro n hn
  obtain ⟨ne,x,ex,fx⟩ := List.isChain_iff_getElem.mp
    (successive (D.way i j) (D.simple i j).isTrail.edges_nodup) n hn
  exact ⟨ne,x,D.middle (i := i) (j := j) (List.mem_toFinset.mpr (List.getElem_mem ..))
    (List.mem_toFinset.mpr (List.getElem_mem ..)) ne ex fx⟩

end

end Multiplicidad.Subdivision
