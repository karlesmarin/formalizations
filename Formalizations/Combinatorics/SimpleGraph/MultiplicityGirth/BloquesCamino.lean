/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AcordesCortos

/-!
# Anclas de los bloques consecutivos de un camino

En un camino hamiltoniano se agrupan los vértices en bloques
consecutivos de a lo sumo L posiciones. El primer vértice de cada bloque
es un ancla. Desde ella se alcanza cada posición del bloque con menos
de L aristas del camino. Se admite un último bloque incompleto y se
pueden reservar índices de bloques sobrantes.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Conexiones que conservan las aristas exteriores al camino como marcas independientes.

## Main results

* `path_section`: Trazo del camino entre dos posiciones con su longitud exacta.
* `anchors`: Asignación uniforme a anclas por división euclídea.
-/

@[expose] public section

namespace Multiplicidad.Dispersion

open SimpleGraph Multiplicidad.Tramos Multiplicidad.Betti
open scoped Classical

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V} {p : G.Walk u v}

theorem path_section (hp : p.IsPath) {i j : Nat} (lo : i ≤ j) (hi : j ≤ p.length) :
    ∃ T : Finset (Sym2 V), Trace G (p.getVert i) (p.getVert j) T ∧
      T.card = j-i ∧ T ⊆ p.edges.toFinset := by
  let T := (Finset.Ico i j).image (stepEdge p)
  have bound : ∀ k ∈ Finset.Ico i j, k < p.length :=
    fun k hk => (Finset.mem_Ico.mp hk).2.trans_le hi
  have inj : Set.InjOn (stepEdge p) (↑(Finset.Ico i j)) :=
    fun _ ha _ hb eq => step_inj hp (bound _ ha) (bound _ hb) eq
  have sub : T ⊆ p.edges.toFinset := by
    intro e he
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp he
    exact List.mem_toFinset.mpr (p.mk_mem_edges_iff_exists.mpr ⟨k,bound k hk,rfl⟩)
  refine ⟨T,⟨fun _ h => p.edges_subset_edgeSet (List.mem_toFinset.mp (sub h)),?_⟩,?_,sub⟩
  · intro x
    unfold T
    rw [Finset.sum_image inj]
    exact interval_pulse p x lo hi
  · unfold T
    rw [Finset.card_image_of_injOn inj]
    simp

theorem anchors (hp : p.IsHamiltonian) {N L : Nat} (hL : 0 < L)
    (bound : p.length < N*L) :
    ∃ (center : Fin N → V) (label : V → Fin N) (P : V → Finset (Sym2 V)),
      ∀ x, Trace G (center (label x)) x (P x) ∧ (P x).card < L ∧ P x ⊆ p.edges.toFinset := by
  let center (a : Fin N) := p.getVert (a.val*L)
  have pick (x : V) : ∃ (a : Fin N) (T : Finset (Sym2 V)),
      Trace G (center a) x T ∧ T.card < L ∧ T ⊆ p.edges.toFinset := by
    obtain ⟨k,hk,le⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support x)
    have fit : k / L < N := (Nat.div_lt_iff_lt_mul hL).mpr (le.trans_lt bound)
    have go := Nat.div_mul_le_self k L
    obtain ⟨T,trace,size,sub⟩ := path_section hp.isPath go le
    rw [hk] at trace
    refine ⟨⟨_,fit⟩,T,trace,?_,sub⟩
    rw [size,Nat.mul_comm]
    have := Nat.mod_add_div k L
    have := Nat.mod_lt k hL
    omega
  choose a T h using pick
  exact ⟨center,a,T,h⟩

end Multiplicidad.Dispersion
