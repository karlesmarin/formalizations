/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DistanciaCodigo

/-!
# Biyectividad entre soportes pares y palabras del código

En un grafo simple finito, las palabras binarias del núcleo de incidencia y los conjuntos pares de aristas se identifican biyectivamente mediante soporte e indicador. Hay exactamente 2^b conjuntos pares, incluido el vacío, y dos grafos en los mismos vértices con iguales conjuntos pares tienen el mismo primer Betti.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La prueba no supone conexidad, rango positivo ni ausencia de puentes.

## Main results

* `flag_marks`: El indicador recupera la palabra binaria completa
* `supportEquiv`: Equivalencia entre palabras y subconjuntos pares
* `evens_card`: Cardinalidad exacta 2^b
* `rank_by_evens`: El primer Betti se recupera de los soportes pares
-/

@[expose] public section

namespace Multiplicidad.Ciclos

open SimpleGraph Multiplicidad.Betti Multiplicidad.Paridad Module
open scoped ENat Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

theorem mem_marks (x : H.edgeSet → ZMod 2) (e : H.edgeSet) :
    e.val ∈ marks x ↔ x e ≠ 0 := by
  constructor
  · intro h
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
    have same : i = e := Subtype.ext eq
    exact same ▸ (Finset.mem_filter.mp hi).2
  exact fun h => Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem flag_marks (x : H.edgeSet → ZMod 2) : (fun e : H.edgeSet => flag (marks x) e.val) = x := by
  funext e
  unfold flag
  simp only [mem_marks]
  by_cases z : x e = 0
  · simp [z]
  have one := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ z
  simp [one]

def evens (G : SimpleGraph V) : Set (Finset (Sym2 V)) :=
  {T | (∀ e ∈ T, e ∈ G.edgeSet) ∧ EvenEdges T}

def supportEquiv (G : SimpleGraph V) : code G ≃ evens G where
  toFun := fun x => ⟨marks x.val,marks_sub x.val,(marks_even x.val).mp x.property⟩
  invFun := fun T => ⟨fun e => flag T.val e.val,(marks_even _).mpr (by
    rw [marks_flag T.property.1]
    exact T.property.2)⟩
  left_inv := fun x => Subtype.ext (flag_marks x.val)
  right_inv := fun T => Subtype.ext (marks_flag T.property.1)

theorem evens_card (G : SimpleGraph V) : Nat.card (evens G) = 2 ^ betti G := by
  let _ : Fintype (code G) := Fintype.ofFinite _
  rw [← Nat.card_congr (supportEquiv G), Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod 2) (V := code G),ZMod.card,dimension]

theorem rank_by_evens (eq : evens G = evens H) : betti G = betti H := by
  apply (Nat.pow_right_injective (by decide : 2 ≤ 2))
  change 2 ^ betti G = 2 ^ betti H
  rw [← evens_card,← evens_card,eq]

end

end Multiplicidad.Ciclos
