/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DimensionCodigo
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CinturaPar
public import Mathlib.InformationTheory.Hamming

/-!
# Soportes pares y palabras del código de ciclos

El soporte de una palabra binaria indexada por las aristas presentes es un conjunto finito de pares no ordenados y su cardinal coincide con el peso de Hamming. La palabra pertenece al núcleo de la incidencia exactamente cuando su soporte es par. Todo subconjunto de las aristas presentes se recupera mediante su indicador.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La igualdad de paridad se verifica también en los vértices aislados, que no aparecen como filas de la matriz.

## Main results

* `marks_card`: Cardinal del soporte y peso de Hamming
* `marks_even`: Caracterización de las palabras del núcleo por la paridad de su soporte
* `marks_flag`: Todo conjunto de aristas se recupera de su indicador binario
-/

@[expose] public section

namespace Multiplicidad.Ciclos

open SimpleGraph Multiplicidad.Betti Multiplicidad.Paridad
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {H : SimpleGraph V} [Fintype H.edgeSet]

def marks (x : H.edgeSet → ZMod 2) : Finset (Sym2 V) :=
  (Finset.univ.filter (fun e => x e ≠ 0)).image Subtype.val

theorem marks_card (x : H.edgeSet → ZMod 2) : (marks x).card = hammingNorm x :=
  Finset.card_image_of_injective _ Subtype.val_injective

theorem marks_sub (x : H.edgeSet → ZMod 2) : ∀ e ∈ marks x, e ∈ H.edgeSet := by
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact i.property

theorem marks_sum (x : H.edgeSet → ZMod 2) (u : H.support) :
    (∑ e ∈ marks x, pulse u.val e) = (incidence H).mulVecLin x u := by
  unfold marks
  rw [Finset.sum_image (Subtype.val_injective.injOn),Finset.sum_filter]
  change _ = ∑ e : H.edgeSet, pulse u.val e.val * x e
  apply Finset.sum_congr rfl
  intro e _
  by_cases z : x e = 0
  · simp [z]
  have o : x e = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ z
  simp [o]

theorem marks_even (x : H.edgeSet → ZMod 2) : x ∈ code H ↔ EvenEdges (marks x) := by
  rw [code,LinearMap.mem_ker]
  constructor
  · intro hx u
    by_cases inH : u ∈ H.support
    · exact (marks_sum x ⟨u,inH⟩).trans (congrFun hx _)
    apply Finset.sum_eq_zero
    intro e he
    have h := marks_sub x e he
    apply ite_eq_right
    intro m
    apply inH
    clear he
    induction e using Sym2.ind with
    | _ v w =>
      have a : H.Adj v w := h
      rcases Sym2.mem_iff.mp m with rfl|rfl
      · exact ⟨w,a⟩
      · exact ⟨v,a.symm⟩
  · intro h
    funext u
    exact (marks_sum x u).symm.trans (h u.val)

theorem marks_flag {T : Finset (Sym2 V)} (ht : ∀ e ∈ T, e ∈ H.edgeSet) :
    marks (fun e : H.edgeSet => flag T e.val) = T := by
  ext e
  simp only [marks, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i,h,rfl⟩
    by_contra hn
    simp [flag,hn] at h
  · intro h
    exact ⟨⟨e,ht e h⟩,by simp [flag,h],rfl⟩

end

end Multiplicidad.Ciclos
