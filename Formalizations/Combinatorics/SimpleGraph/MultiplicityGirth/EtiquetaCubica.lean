/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CambiarIndices
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TrianguloSistole

/-!
# Vecinos y etiquetados parciales del soporte cúbico

Las tres aristas de cada estrella activa de un grafo cúbico simple llegan a tres vecinos activos distintos. Un patrón sobre k índices se interpreta por una aplicación inyectiva de sus k etiquetas a los vértices activos. Las incidencias marcadas han de existir en el grafo, sin requerir que formen un subgrafo inducido. Esta interpretación se conserva al identificar dos patrones mediante la comprobación de permutaciones.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Interfaz de etiquetas de la cobertura cúbica. No restringe la conectividad del soporte.

## Main results

* `neighbors_card`: Tres vecinos reales distintos por vértice activo.
* `relabel_picture`: Transporta una realización por la identificación aceptada.
-/

@[expose] public section

namespace Multiplicidad.TablaCubica

open Multiplicidad.Subdivision Multiplicidad.KWW
open scoped Classical
noncomputable section

variable {V E : Type} {G : Multi V E}

def opposite (G : Multi V E) (x : V) (i : E) : V :=
  if G.src i = x then G.dst i else G.src i

theorem opposite_edge {x y : V} {i : E} (h : edge G i = s(x,y)) :
    opposite G x i = y := by
  rcases Sym2.eq_iff.mp h with ⟨l,r⟩|⟨l,r⟩
  · simp [opposite,l,r]
  simp [opposite,l,r]
  intro eq
  exact eq.symm

variable [Fintype V] [Fintype E]

def neighbors (G : Multi V E) (x : V) := (active G).filter ((readGraph G).Adj x)

theorem neighbors_card (hs : Simple G) (cub : Cubic G) {x : V} (hx : x ∈ active G) :
    (neighbors G x).card = 3 := by
  have display (i : E) (hi : i ∈ star G x) : edge G i = s(x,opposite G x i) := by
    rcases star_iff.mp hi with rfl|rfl
    · simp [edge,opposite]
    simp [edge,opposite,hs.1 i,Sym2.eq_swap]
  have eq : neighbors G x = (star G x).image (opposite G x) := by
    ext y
    rw [neighbors,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨_,h⟩
      obtain ⟨i,hi⟩ := adj_label hs h
      refine ⟨i,star_iff.mpr ?_,opposite_edge hi⟩
      rcases Sym2.eq_iff.mp hi with h|h
      · exact Or.inl h.1.symm
      exact Or.inr h.2.symm
    rintro ⟨i,hi,rfl⟩
    have mem : s(x,opposite G x i) ∈ (readGraph G).edgeSet := by
      rw [read_edges hs]
      exact ⟨i,display i hi⟩
    refine ⟨touched ((star_iff (e := i)).mpr ?_),mem⟩
    unfold opposite
    split
    · exact Or.inr rfl
    exact Or.inl rfl
  have inj : Set.InjOn (opposite G x) (↑(star G x) : Set E) := by
    intro i hi j hj h
    apply hs.2
    rw [display i hi,display j hj,h]
  rw [eq,Finset.card_image_of_injOn inj,cub _ hx]

structure Picture (G : Multi V E) (k a : Nat) (f : Nat → V) : Prop where
  activeAt : ∀ i < k, f i ∈ active G
  inj : ∀ i < k, ∀ j < k, f i = f j → i = j
  inc : ∀ i < 16, ∀ j < 16, a.testBit (16*i+j) = true →
    i < k ∧ j < k ∧ (readGraph G).Adj (f i) (f j)
  sym : ∀ i < 16, ∀ j < 16, a.testBit (16*i+j) = true → a.testBit (16*j+i) = true

variable {k a b p : Nat} {f : Nat → V}

theorem relabel_picture (h : Picture G k a f) (hk : k ≤ 16) (pass : equalUpTo k p a b = true) :
    ∃ g : Nat → V, Picture G k b g := by
  have shape (i) (hi : i < 16) (j) (hj : j < 16) (m : a.testBit (16*i+j) = true) :
      i < k ∧ j < k := ⟨(h.inc _ hi _ hj m).1,(h.inc _ hi _ hj m).2.1⟩
  obtain ⟨r,lt,inj,inc⟩ := child_relabel hk shape h.sym pass
  refine ⟨f ∘ r,fun i hi => h.activeAt _ (lt i hi),?_,?_,?_⟩
  · exact fun i hi j hj e => inj i hi j hj (h.inj _ (lt i hi) _ (lt j hj) e)
  · intro i hi j hj m
    obtain ⟨ki,kj,q,_⟩ := inc i hi j hj m
    exact ⟨ki,kj,(h.inc _ ((lt i ki).trans_le hk) _ ((lt j kj).trans_le hk) q).2.2⟩
  exact fun i hi j hj m => (inc i hi j hj m).2.2.2

end

end Multiplicidad.TablaCubica
