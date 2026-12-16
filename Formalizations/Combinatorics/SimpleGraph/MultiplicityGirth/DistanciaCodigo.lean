/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SoporteCodigo

/-!
# Distancia mínima de un código de ciclos y cintura del grafo

Se usan la norma y la distancia de Hamming de Mathlib. Para todo grafo simple finito y entero natural d, la cintura es al menos d exactamente cuando toda pareja de palabras distintas está a distancia al menos d. Si el primer Betti es positivo, el mínimo de esas distancias se alcanza y coincide con la cintura.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La dimensión se certifica a la vez que la distancia. El número de columnas es el cardinal del propio conjunto de aristas y para un bosque la condición de distancia es vacía.

## Main results

* `weight_iff`: Umbrales de cintura como pesos mínimos de las palabras no nulas
* `distance_iff`: Umbrales exactos de distancia entre palabras distintas
* `parameters`: Dimensión y distancia mínima exactas en rango positivo
-/

@[expose] public section

namespace Multiplicidad.Ciclos

open SimpleGraph Multiplicidad.Betti Multiplicidad.Paridad Module
open scoped ENat Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)

theorem weight_iff (d : Nat) :
    (d : ℕ∞) ≤ H.egirth ↔ ∀ x ∈ code H, x ≠ 0 → d ≤ hammingNorm x := by
  rw [girth_iff]
  constructor
  · intro h x hx ne
    rw [← marks_card]
    refine h _ (marks_sub x) ((marks_even x).mp hx) (Finset.card_pos.mp ?_)
    rw [marks_card]
    exact hammingNorm_pos_iff.mpr ne
  · intro h T ht hp ne
    let x := fun e : H.edgeSet => flag T e.val
    have eq : marks x = T := marks_flag ht
    have weight : hammingNorm x = T.card := (marks_card x).symm.trans (congrArg Finset.card eq)
    have hx : x ∈ code H := (marks_even x).mpr (by rwa [eq])
    have pos : 0 < hammingNorm x := weight.symm ▸ Finset.card_pos.mpr ne
    exact (h x hx (hammingNorm_pos_iff.mp pos)).trans_eq weight

def distances : Set Nat := {n | ∃ x ∈ code H, ∃ y ∈ code H, x ≠ y ∧ hammingDist x y = n}

theorem distance_iff (d : Nat) :
    (d : ℕ∞) ≤ H.egirth ↔ ∀ n ∈ distances H, d ≤ n := by
  rw [weight_iff]
  constructor
  · rintro h n ⟨x,hx,y,hy,ne,rfl⟩
    rw [hammingDist_eq_hammingNorm]
    exact h _ ((code H).add_mem ((code H).neg_mem hx) hy) (mt neg_add_eq_zero.mp ne)
  · intro h x hx ne
    exact h _ ⟨x,hx,0,(code H).zero_mem,ne,hammingDist_zero_right x⟩

theorem parameters (hb : 0 < betti H) :
    finrank (ZMod 2) (code H) = betti H ∧
    ∃ d : Nat, IsLeast (distances H) d ∧ (d : ℕ∞) = H.egirth := by
  have pos : 0 < finrank (ZMod 2) (code H) := (dimension H).symm ▸ hb
  obtain ⟨x,hx⟩ := finrank_pos_iff_exists_ne_zero.mp pos
  have ne : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  have ex : (distances H).Nonempty :=
    ⟨_,x.val,x.property,0,(code H).zero_mem,ne,hammingDist_zero_right x.val⟩
  have low : IsLeast (distances H) (sInf (distances H)) :=
    ⟨Nat.sInf_mem ex,fun _ h => Nat.sInf_le h⟩
  refine ⟨dimension H,_,low,ENat.eq_of_forall_natCast_le_iff (fun a => ?_)⟩
  rw [ENat.natCast_le_natCast,distance_iff]
  exact ⟨fun h _ h' => h.trans (low.2 h'),fun h => h _ low.1⟩

end

end Multiplicidad.Ciclos
