/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.MultigrafoBinario
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CinturaPar

/-!
# Palabras binarias de un multigrafo sin lazos ni paralelas

Cuando los pares de extremos son distintos y cada par identifica una sola arista, los identificadores seleccionados por una palabra se leen como un subconjunto de las aristas simples. Las ecuaciones binarias de vértices equivalen exactamente a la paridad del soporte de pares.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La simplicidad se explicita sólo para esta comparación con el modelo de SimpleGraph. Durante contracciones y subdivisiones se permite la multiplicidad.

## Main results

* `labels_flag`: El indicador recupera cada conjunto de pares presentes
* `flag_labels`: El soporte recupera todos los bits si los identificadores no se confunden
* `valid_iff_even`: Equivalencia entre las ecuaciones binarias y la paridad del soporte
-/

@[expose] public section

namespace Multiplicidad.Subdivision

open Multiplicidad.Betti Multiplicidad.Paridad
open scoped ENat Classical
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq V] {G : Multi V E}

def labels (G : Multi V E) (x : E → ZMod 2) := (support x).image (edge G)

theorem label_mem (hs : Simple G) (x : E → ZMod 2) (e : E) :
    edge G e ∈ labels G x ↔ x e ≠ 0 := by
  constructor
  · intro h
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
    exact hs.2 eq ▸ (Finset.mem_filter.mp hi).2
  exact fun h => Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem labels_flag {T : Finset (Sym2 V)} (sub : ∀ a ∈ T, a ∈ Set.range (edge G)) :
    labels G (fun e => flag T (edge G e)) = T := by
  ext a
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have ne := (Finset.mem_filter.mp hi).2
    by_contra miss
    simp [flag,miss] at ne
  · intro h
    obtain ⟨i,rfl⟩ := sub a h
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by simp [flag,h]⟩,rfl⟩

theorem flag_labels (hs : Simple G) (x : E → ZMod 2) :
    (fun e => flag (labels G x) (edge G e)) = x := by
  funext e
  simp only [flag,label_mem hs]
  by_cases z : x e = 0
  · simp [z]
  have o := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ z
  simp [o]

variable [Fintype V]

theorem test_labels (hs : Simple G) (x : E → ZMod 2) (f : V → ZMod 2) :
    test G x f = ∑ v, f v * (∑ e ∈ labels G x, pulse v e) := by
  rw [test_support]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,labels,Finset.sum_image hs.2.injOn]
  exact Finset.sum_congr rfl fun e _ => (cut_pair f (hs.1 e)).symm

theorem valid_iff_even (hs : Simple G) (x : E → ZMod 2) :
    Valid G x ↔ EvenEdges (labels G x) := by
  constructor
  · intro h u
    have t := h (fun v => if u = v then 1 else 0)
    rw [test_labels hs] at t
    simpa [ite_mul] using t
  · intro h f
    rw [test_labels hs]
    exact Finset.sum_eq_zero fun v _ => by rw [h v,mul_zero]

end

end Multiplicidad.Subdivision
