/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ComponenteCubica

/-!
# Desconexión de la parte activa de un grafo cúbico

Si el soporte de un grafo cúbico simple de rango b tiene menos de 2b−2 vértices, la fórmula de Euler del rango garantiza dos componentes distintas del soporte. Separando una de las otras se obtienen dos conjuntos de aristas no vacíos y cerrados por incidencia. La distancia d ≥ 3 impone por tanto un coste total de al menos 4d. Se permite que las longitudes naturales sean cero.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Reduce las comprobaciones finitas a doce y dieciséis vértices sin perder grafos desconectados. No clasifica los grafos de esos órdenes.

## Main results

* `two_closed_parts`: Doble recuento en las dos partes cerradas.
* `small_cubic_support`: Cota de coste al haber menos de 2b−2 vértices activos.
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Nucleos Multiplicidad.Betti
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] {G : Multi V E} {w : E → Nat}
variable {d m b : Nat}

theorem two_closed_parts (hs : Simple G) (cub : Cubic G) (hw : Distance G d w) (hd : 3 ≤ d)
    (R : Finset E) (i j : E) (hi : i ∉ R) (hj : j ∈ R)
    (same : ∀ a, ∀ e ∈ patch G a, e ∈ R ↔ a ∈ R) :
    4*d ≤ cost w := by
  have one := closed_mass hs cub hw hd R i hi (fun a ha e he h => ha ((same a e he).mp h))
  have two := closed_mass hs cub hw hd Rᶜ j (by simpa) (by
    intro a ha e he
    simpa only [Finset.mem_compl,same a e he] using ha)
  have f : (∑ e ∈ R, w e) + cost (keep R w) = cost w := sum_keep R w
  have g : (∑ e ∈ Rᶜ, w e) + cost (keep Rᶜ w) = cost w := sum_keep Rᶜ w
  have total : (∑ e ∈ R, w e) + ∑ e ∈ Rᶜ, w e = cost w := Finset.sum_add_sum_compl _ _
  omega

theorem small_cubic_support (hs : Simple G) (cub : Cubic G)
    (state : Realizes G b d m w) (hd : 3 ≤ d) (small : (active G).card < 2*b-2) :
    4*d ≤ m := by
  let H := readGraph G
  let J := H.induce H.support
  have many : 1 < Nat.card J.ConnectedComponent := by
    have r := read_rank hs state.1
    rw [betti,read_size hs,active_card hs] at r
    change 1 < Nat.card ((readGraph G).induce (readGraph G).support).ConnectedComponent
    have c := cubic_total hs cub
    omega
  let _ : Fintype J.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at many
  let _ := Fintype.one_lt_card_iff_nontrivial.mp many
  obtain ⟨u,v,ne⟩ := exists_pair_ne J.ConnectedComponent
  obtain ⟨x,hx⟩ : ∃ a, J.connectedComponentMk a = u := Quot.exists_rep u
  obtain ⟨y,hy⟩ : ∃ a, J.connectedComponentMk a = v := Quot.exists_rep v
  let P (a : V) := ∃ h : a ∈ H.support, J.connectedComponentMk ⟨a,h⟩ = v
  have adj (e : E) : H.Adj (G.src e) (G.dst e) := by
    have mem : s(G.src e,G.dst e) ∈ (readGraph G).edgeSet := by
      rw [read_edges hs]
      exact ⟨e,rfl⟩
    exact mem
  have along (e : E) : P (G.src e) ↔ P (G.dst e) := by
    let x' : H.support := ⟨_,(adj e).mem_support_left⟩
    let y' : H.support := ⟨_,(adj e).mem_support_right⟩
    have j : J.Adj x' y' := adj e
    have eq := SimpleGraph.ConnectedComponent.sound j.reachable
    exact ⟨fun ⟨_,h⟩ => ⟨_,eq.symm.trans h⟩,fun ⟨_,h⟩ => ⟨_,eq.trans h⟩⟩
  let R := Finset.univ.filter (fun e => P (G.src e))
  have link (a : V) (i : E) (hi : i ∈ star G a) : i ∈ R ↔ P a := by
    simp only [R,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases star_iff.mp hi with rfl|rfl
    · exact Iff.rfl
    exact along i
  have seen (a : H.support) : ∃ i, i ∈ star G a.val := by
    obtain ⟨z,hz⟩ := a.property
    have h : s(a.val,z) ∈ (readGraph G).edgeSet := hz
    rw [read_edges hs] at h
    obtain ⟨i,hi⟩ := h
    refine ⟨i,star_iff.mpr ?_⟩
    rcases Sym2.eq_iff.mp hi with h|h
    · exact Or.inl h.1.symm
    exact Or.inr h.2.symm
  obtain ⟨i,hi⟩ := seen x
  obtain ⟨j,hj⟩ := seen y
  have out : i ∉ R := by
    intro h
    obtain ⟨_,e⟩ := (link _ i hi).mp h
    exact ne (hx.symm.trans e)
  have ins : j ∈ R := (link _ j hj).mpr ⟨_,hy⟩
  rw [← state.2.2]
  apply two_closed_parts hs cub state.2.1 hd R i j out ins
  intro a e he
  rcases Finset.mem_union.mp he with h|h
  · exact (link _ e h).trans (link _ a (left_star G a)).symm
  exact (link _ e h).trans (link _ a (right_star G a)).symm

end

end Multiplicidad.KWW
