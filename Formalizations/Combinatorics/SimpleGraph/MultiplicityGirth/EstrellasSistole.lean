/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.LecturaSimple

/-!
# Estrellas de vértices y doble recuento en un grafo etiquetado

Se describen las estrellas por conjuntos de etiquetas y su unión de soportes por el conjunto de vértices activos. En un grafo simple el recuento simultáneo de los pesos de todas las estrellas cuenta dos veces cada arista. Los vértices aislados no contribuyen.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Primera identidad de recuento de Kennard, Wiemeler y Wilking, lema 2.4(1), para pesos enteros no negativos. No se suponen conexidad ni regularidad.

## Main results

* `star_iff`: Incidencia con uno de los dos extremos
* `active_card`: El soporte leído como grafo simple cuenta exactamente los vértices activos
* `sum_star`: La suma de los pesos de las estrellas es el doble del total
* `sum_valence`: Identidad de grados en los vértices activos
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Nucleos
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] {G : Multi V E} {e : E} {v : V}

def star (G : Multi V E) (v : V) :=
  Finset.univ.filter (fun i => v = G.src i ∨ v = G.dst i)

theorem star_iff : e ∈ star G v ↔ v = G.src e ∨ v = G.dst e := by
  simp [star]

theorem left_star (G : Multi V E) (e : E) : e ∈ star G (G.src e) :=
  star_iff.mpr (Or.inl rfl)

theorem right_star (G : Multi V E) (e : E) : e ∈ star G (G.dst e) :=
  star_iff.mpr (Or.inr rfl)

variable [Fintype V]

def active (G : Multi V E) := Finset.univ.filter (fun v => (star G v).Nonempty)

theorem active_iff : v ∈ active G ↔ (star G v).Nonempty := by
  simp [active]

theorem touched (h : e ∈ star G v) : v ∈ active G :=
  active_iff.mpr ⟨e,h⟩

theorem active_card (hs : Simple G) : Nat.card (readGraph G).support = (active G).card := by
  have eq : (readGraph G).support = ↑(active G) := by
    ext x
    rw [Finset.mem_coe,active_iff]
    constructor
    · rintro ⟨y,h⟩
      have m : s(x,y) ∈ (readGraph G).edgeSet := h
      rw [read_edges hs] at m
      obtain ⟨i,hi⟩ := m
      refine ⟨i,star_iff.mpr ?_⟩
      rcases Sym2.eq_iff.mp hi with h|h
      · exact Or.inl h.1.symm
      · exact Or.inr h.2.symm
    rintro ⟨i,hi⟩
    have m : s(G.src i,G.dst i) ∈ (readGraph G).edgeSet := by
      rw [read_edges hs]
      exact ⟨i,rfl⟩
    have a : (readGraph G).Adj (G.src i) (G.dst i) := m
    rcases star_iff.mp hi with rfl|rfl
    · exact a.mem_support_left
    · exact a.mem_support_right
  rw [eq]
  exact Set.ncard_coe_finset (active G)

theorem sum_star (hs : Simple G) (w : E → Nat) :
    (∑ v ∈ active G, ∑ i ∈ star G v, w i) = 2 * cost w := by
  unfold cost star
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have eq : (active G).filter (fun v => v = G.src i ∨ v = G.dst i) = {G.src i,G.dst i} := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨fun h => h.2,fun h => ⟨touched (star_iff.mpr h),h⟩⟩
  rw [← Finset.sum_filter,eq,Finset.sum_pair (hs.1 i),two_mul]

theorem sum_valence (hs : Simple G) :
    (∑ v ∈ active G, (star G v).card) = 2 * Nat.card E := by
  simpa only [cost,Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,
    Nat.card_eq_fintype_card] using sum_star hs (fun _ => 1)

end

end Multiplicidad.KWW
