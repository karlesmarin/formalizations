/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CocientePesos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.NucleoReal

/-!
# Transporte de los programas entero y real al suprimir cadenas

Cuando cada ciclo contiene completas las clases que encuentra, se conserva la factibilidad de todas las longitudes enteras al agruparlas por clases. Si cada clase tiene representante se puede levantar cualquier solución reducida sin coste adicional. El mismo argumento con pesos reales no negativos demuestra la igualdad exacta de los óptimos de los dos programas lineales.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La sección elegida concentra la masa de cada clase en una sola arista. Las restantes reciben peso cero, permitido en ambos problemas.

## Main results

* `bundle_fits`: Equivalencia de las restricciones de ciclo enteras
* `lift_fits`: Levantamiento de una asignación entera sin coste adicional
* `bundle_allows`: Paso al programa real reducido
* `narrow_price`: Igualdad de precios antes y después de suprimir cadenas
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open scoped Classical
noncomputable section

variable {E I : Type} [Fintype E] {A : Core E} {π : E → I} {d : Nat}

theorem bundle_fits (sat : Saturated A π) {x : E → Nat} :
    Fits (narrow A π) d (bundle π x) ↔ Fits A d x := by
  constructor
  · intro h C hC
    rw [← bundle_cycle sat x hC]
    exact h _ (Finset.mem_image_of_mem _ hC)
  · intro h D hD
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hD
    rw [bundle_cycle sat x hC]
    exact h C hC

theorem bundle_nonneg {x : E → ℝ} (pos : ∀ e, 0 ≤ x e) (π : E → I) (i : I) :
    0 ≤ bundle π x i := by
  apply Finset.sum_nonneg
  intro e _
  split
  · exact pos _
  exact le_rfl

theorem bundle_allows (sat : Saturated A π) {x : E → ℝ} (h : Allows A x) :
    Allows (narrow A π) (bundle π x) := by
  refine ⟨bundle_nonneg h.1 π,?_⟩
  intro D hD
  obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hD
  rw [bundle_cycle sat x hC]
  exact h.2 C hC

variable [Fintype I]

theorem lift_fits (sat : Saturated A π) (onto : Function.Surjective π)
    {y : I → Nat} (h : Fits (narrow A π) d y) :
    ∃ x, Fits A d x ∧ cost x = cost y := by
  obtain ⟨s,inv⟩ := onto.hasRightInverse
  refine ⟨bundle s y,(bundle_fits sat).mp ?_,bundle_cost s y⟩
  rwa [bundle_section inv]

theorem lift_allows (sat : Saturated A π) (onto : Function.Surjective π)
    {y : I → ℝ} (h : Allows (narrow A π) y) :
    ∃ x, Allows A x ∧ cost x = cost y := by
  obtain ⟨s,inv⟩ := onto.hasRightInverse
  refine ⟨bundle s y,⟨bundle_nonneg h.1 s,?_⟩,bundle_cost s y⟩
  intro C hC
  rw [← bundle_cycle sat _ hC, bundle_section inv]
  exact h.2 _ (Finset.mem_image_of_mem _ hC)

theorem narrow_price (sat : Saturated A π) (onto : Function.Surjective π) :
    price (narrow A π) = price A := by
  apply le_antisymm
  · obtain ⟨x,hx,eq⟩ := (real_minimum A).1
    have le := (real_minimum _).2 _ (bundle_allows sat hx.1)
    exact le.trans_eq ((bundle_cost π x).trans eq)
  obtain ⟨y,hy,eq⟩ := (real_minimum (narrow A π)).1
  obtain ⟨x,hx,costeq⟩ := lift_allows sat onto hy.1
  exact ((real_minimum A).2 _ hx).trans_eq (costeq.trans eq)

end

end Multiplicidad.Nucleos
