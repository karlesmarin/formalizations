/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.NucleosFinitos

/-!
# Suma de pesos a lo largo de las cadenas de un núcleo

Una aplicación π agrupa las aristas de un sistema de ciclos en clases. Si cada ciclo es unión de clases enteras, sumar los pesos por fibras conserva exactamente la longitud de cada ciclo proyectado y la suma total. Elegir un representante de cada clase permite la operación inversa sobre los pesos agregados.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La suma se formula en cualquier monoide aditivo conmutativo. Esta operación proyecta soportes de ciclos y no presupone que una combinación de clases sea un ciclo.

## Main results

* `projected_mem`: Pertenencia de una arista a un ciclo a partir de su clase
* `bundle_cycle`: Conservación de cada suma de ciclo
* `bundle_cost`: Conservación del coste total
* `bundle_section`: Recuperación de un peso agregado mediante una sección
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open scoped Classical
noncomputable section

variable {E I R : Type} {A : Core E} {π : E → I}

def narrow (A : Core E) (π : E → I) : Core I where
  cycles := A.cycles.image (fun C => C.image π)
  cyclic := A.cyclic.image _
  proper := by
    intro D hD
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hD
    exact (A.proper C hC).image _

def Saturated (A : Core E) (π : E → I) : Prop :=
  ∀ C ∈ A.cycles, ∀ e f, π e = π f → (e ∈ C ↔ f ∈ C)

theorem projected_mem (sat : Saturated A π) {C : Finset E} (hC : C ∈ A.cycles) (e : E) :
    π e ∈ C.image π ↔ e ∈ C := by
  constructor
  · intro h
    obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp h
    exact (sat C hC f e eq).mp hf
  exact Finset.mem_image_of_mem π

variable [Fintype E] [AddCommMonoid R]

def bundle (π : E → I) (x : E → R) (i : I) := ∑ e, if π e = i then x e else 0

theorem bundle_sum (π : E → I) (x : E → R) (D : Finset I) :
    (∑ i ∈ D, bundle π x i) = ∑ e, if π e ∈ D then x e else 0 := by
  unfold bundle
  rw [Finset.sum_comm]
  simp

theorem bundle_cycle (sat : Saturated A π) (x : E → R) {C : Finset E} (hC : C ∈ A.cycles) :
    (∑ i ∈ C.image π, bundle π x i) = ∑ e ∈ C, x e := by
  rw [bundle_sum]
  simp_rw [projected_mem sat hC]
  rw [← Finset.sum_filter, show Finset.univ.filter (fun e => e ∈ C) = C by ext; simp]

variable [Fintype I]

theorem bundle_cost (π : E → I) (x : E → R) : cost (bundle π x) = cost x := by
  unfold cost
  rw [bundle_sum]
  simp

theorem bundle_section {s : I → E} (inv : Function.RightInverse s π) (y : I → R) :
    bundle π (bundle s y) = y := by
  funext i
  rw [bundle,← Finset.sum_filter,bundle_sum]
  simp [inv _]

end

end Multiplicidad.Nucleos
