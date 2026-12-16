/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AcordesCortos

/-!
# Centros separados en el soporte de un grafo finito

Para cualquier radio r se seleccionan centros del soporte, separados
entre sí por más de r pasos, que alcanzan todo el soporte en a lo sumo r
pasos. Cada centro determina una componente del grafo inducido sobre el
soporte y todas quedan representadas. Se permiten grafos sin aristas
y aislados en el conjunto ambiente.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Cobertura por recorridos del grafo variable, sin restricciones sobre grados o número de componentes.

## Main results

* `centers_exist`: Existencia por maximalidad de una cobertura separada.
* `Close.trace`: Representación de las rutas a los centros con coste acotado.
* `components_le`: El número de componentes no triviales no supera el de centros.
-/

@[expose] public section

namespace Multiplicidad.Dispersion

open SimpleGraph Multiplicidad.Tramos
open scoped Classical

variable {V : Type} {H : SimpleGraph V} {r s : Nat} {x y z : H.support}

def Close (H : SimpleGraph V) (r : Nat) (x y : H.support) : Prop :=
  ∃ p : H.Walk x.val y.val, p.length ≤ r

theorem Close.symm (h : Close H r x y) : Close H r y x := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse,by rw [Walk.length_reverse]; exact hp⟩

theorem Close.combine (h : Close H r x y) (k : Close H s y z) : Close H (r+s) x z := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p.append q,by rw [Walk.length_append]; omega⟩

theorem Close.trace [DecidableEq V] (h : Close H r x y) :
    ∃ T : Finset (Sym2 V), Trace H x.val y.val T ∧ T.card ≤ r := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨T,ht,small⟩ := Reach.walk p
  exact ⟨T,ht,by omega⟩

theorem supported_walk {a b : V} (p : H.Walk a b) (ha : a ∈ H.support) :
    ∀ x ∈ p.support, x ∈ H.support := by
  induction p with
  | nil => simpa
  | cons h q ih =>
    intro w hw
    rw [Walk.support_cons,List.mem_cons] at hw
    rcases hw with rfl|hw
    · exact ha
    · exact ih h.mem_support_right w hw

theorem Close.component (h : Close H r x y) :
    (H.induce H.support).connectedComponentMk x =
    (H.induce H.support).connectedComponentMk y := by
  obtain ⟨p,_⟩ := h
  exact ConnectedComponent.sound ((p.induce H.support (supported_walk p x.property)).reachable)

variable [Fintype V]

theorem centers_exist (H : SimpleGraph V) (r : Nat) :
    ∃ C : Finset H.support, (∀ a ∈ C, ∀ b ∈ C, Close H r a b → a = b) ∧
      ∀ x : H.support, ∃ a : C, Close H r a.val x := by
  let ok (C : Finset H.support) := ∀ a ∈ C, ∀ b ∈ C, Close H r a b → a = b
  let all := (Finset.univ : Finset (Finset H.support)).filter ok
  have ne : all.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [ok]⟩⟩
  obtain ⟨C,hC,maximal⟩ := Finset.exists_max_image all Finset.card ne
  have sep := (Finset.mem_filter.mp hC).2
  refine ⟨C,sep,?_⟩
  intro u
  by_contra miss
  have far (a : H.support) (ha : a ∈ C) : ¬ Close H r a u := fun h => miss ⟨⟨a,ha⟩,h⟩
  have fresh : u ∉ C := fun h => far u h ⟨Walk.nil,Nat.zero_le _⟩
  have add : ok (insert u C) := by
    intro a ha b hb rel
    rcases Finset.mem_insert.mp ha with rfl|ha' <;> rcases Finset.mem_insert.mp hb with rfl|hb'
    · rfl
    · exact False.elim (far _ hb' rel.symm)
    · exact False.elim (far _ ha' rel)
    · exact sep _ ha' _ hb' rel
  have larger := maximal _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,add⟩)
  rw [Finset.card_insert_of_notMem fresh] at larger
  omega

theorem components_le {C : Finset H.support}
    (cover : ∀ x : H.support, ∃ a : C, Close H r a.val x) :
    Nat.card (H.induce H.support).ConnectedComponent ≤ C.card := by
  let f (a : C) := (H.induce H.support).connectedComponentMk a.val
  have onto : Function.Surjective f := by
    intro k
    obtain ⟨x,rfl⟩ := Quot.exists_rep k
    obtain ⟨a,h⟩ := cover x
    exact ⟨a,h.component⟩
  exact (Nat.card_le_card_of_surjective f onto).trans_eq (by simp)

end Multiplicidad.Dispersion
