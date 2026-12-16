/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RangoEtiquetado

/-!
# Rango restante al borrar una familia de aristas

Si en toda palabra válida el cero en las coordenadas K fuerza el cero en las coordenadas R, entonces al borrar todas las aristas de R el rango baja a lo sumo en el cardinal de K. Se restringe el núcleo de la proyección a las coordenadas supervivientes y se prueba que la restricción es inyectiva.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Esta justificación por incidencia admite el aumento del número de componentes. La condición de ceros forzados se verificará con las ecuaciones de paridad de los vértices de las estrellas.

## Main results

* `sum_keep`: Partición de una suma al borrar una familia de etiquetas
* `keep_valid`: Restricción de una palabra nula en las aristas eliminadas
* `rank_remains`: El descenso del rango está acotado por el número de coordenadas independientes que se anulan
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Module
open scoped Classical
noncomputable section

variable {V E A : Type}

abbrev Keep (R : Finset E) := {e : E // e ∉ R}

def keep (R : Finset E) (x : E → A) (i : Keep R) : A := x i.val

def remains (G : Multi V E) (R : Finset E) : Multi V (Keep R) :=
  ⟨keep R G.src,keep R G.dst⟩

variable [Fintype E] {G : Multi V E} {K R : Finset E}

def Forces (G : Multi V E) (K R : Finset E) : Prop :=
  ∀ x, Valid G x → (∀ e ∈ K, x e = 0) → ∀ e ∈ R, x e = 0

theorem sum_keep [AddCommMonoid A] (R : Finset E) (f : E → A) :
    (∑ i ∈ R, f i) + (∑ j : Keep R, f j.val) = ∑ i, f i := by
  have eq := Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ R) f
  rw [← Finset.sum_attach R f,Finset.attach_eq_univ]
  convert! eq using 4

theorem keep_valid {x : E → ZMod 2} (hx : Valid G x) (h : ∀ i ∈ R, x i = 0) :
    Valid (remains G R) (keep R x) := by
  intro f
  have eq := hx f
  have zero : (∑ i ∈ R, x i * col G f i) = 0 :=
    Finset.sum_eq_zero (fun i hi => by rw [h i hi,zero_mul])
  rw [test,← sum_keep R,zero,zero_add] at eq
  exact eq

theorem rank_remains (h : Forces G K R) : rank G ≤ K.card + rank (remains G R) := by
  let D := LinearMap.ker (project G K)
  have zero (x : D) : ∀ i ∈ R, x.val.val i = 0 := by
    refine h x.val.val x.val.property (fun e he => ?_)
    exact congrFun (LinearMap.mem_ker.mp x.property) ⟨e,he⟩
  let restriction : D →ₗ[ZMod 2] space (remains G R) :=
    { toFun := fun x => ⟨keep R x.val.val,keep_valid x.val.property (zero x)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective restriction := by
    intro x y eq
    apply Subtype.ext
    apply Subtype.ext
    funext e
    by_cases he : e ∈ R
    · exact (zero x e he).trans (zero y e he).symm
    exact congrFun (congrArg Subtype.val eq) ⟨e,he⟩
  exact (zero_bound G K).trans
    (Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective inj) _)

end

end Multiplicidad.KWW
