/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TopesSistole

/-!
# Rango del código de incidencia de un grafo etiquetado

Se dota de estructura de subespacio a las palabras que satisfacen todas las ecuaciones binarias de incidencia. Su rango se recupera mediante su cardinal. Anular las coordenadas de un conjunto K reduce la dimensión en a lo sumo el cardinal de K.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Esta es la cuenta por rango y nulidad que se usa para los complementos de las estrellas del lema 2.4 de Kennard, Wiemeler y Wilking. Se permite que el grafo residual pierda la conexidad.

## Main results

* `word_count`: El código binario tiene dos elevado al rango palabras
* `realized_rank`: El registro de cardinal de palabras determina la dimensión
* `zero_bound`: Cota de codimensión al imponer ceros en las coordenadas seleccionadas
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Module
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype E] {G : Multi V E} {b : Nat}

def space (G : Multi V E) : Submodule (ZMod 2) (E → ZMod 2) where
  carrier := {x | Valid G x}
  zero_mem' := zero_valid G
  add_mem' := by
    intro x y hx hy
    change Valid G x at hx
    change Valid G y at hy
    intro f
    change test G (x+y) f = 0
    simp only [test,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (hx f) (hy f)).trans (zero_add _)
  smul_mem' := by
    intro k x hx
    change Valid G x at hx
    intro f
    change test G (k • x) f = 0
    simp only [test,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    exact (congrArg (k * ·) (hx f)).trans (mul_zero _)

def rank (G : Multi V E) := finrank (ZMod 2) (space G)

theorem word_count (G : Multi V E) : Nat.card (Words G) = 2 ^ rank G := by
  let _ : Fintype (space G) := Fintype.ofFinite _
  change Nat.card (space G) = 2 ^ rank G
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
  rfl

theorem realized_rank (h : Nat.card (Words G) = 2^b) : rank G = b :=
  Nat.pow_right_injective (by decide : 2 ≤ 2) ((word_count G).symm.trans h)

def project (G : Multi V E) (K : Finset E) : space G →ₗ[ZMod 2] (K → ZMod 2) where
  toFun := fun x i => x.val i.val
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem zero_bound (G : Multi V E) (K : Finset E) :
    rank G ≤ K.card + finrank (ZMod 2) (LinearMap.ker (project G K)) := by
  have eq := (project G K).finrank_range_add_finrank_ker
  have bound := (project G K).range.finrank_le
  rw [Module.finrank_pi,Fintype.card_coe] at bound
  unfold rank
  omega

end

end Multiplicidad.KWW
