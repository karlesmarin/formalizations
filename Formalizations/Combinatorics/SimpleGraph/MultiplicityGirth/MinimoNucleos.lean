/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.NucleosFinitos
public import Mathlib.Data.Nat.Find

/-!
# Mínimo entero efectivo en una familia de núcleos

En una familia no vacía de núcleos con aristas finitas el coste entero
mínimo para distancia d se alcanza, incluso exigiendo que cada longitud
pertenezca al intervalo de 0 a d. Con ello queda legitimada la restricción
de cada región real al cubo acotado de lado d para calcular el óptimo
entero. La construcción exige que cada ciclo sea no vacío, sin hipótesis
adicionales para ciclos de una o dos aristas. La función definida es
el mínimo de programas de longitudes y no el de grafos a priori.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Existencia y caracterización variacional del mínimo en el modelo finito del artículo.

## Main results

* `attains`: El coste mínimo se alcanza en la familia no vacía.
* `least`: Comparación con todo núcleo y toda solución entera.
* `attains_capped`: El propio óptimo se alcanza tras imponer el recorte.
* `length_lb`: La longitud total mínima es al menos la distancia.
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open scoped Classical
noncomputable section

variable {ι : Type} [Nonempty ι] {E : ι → Type} [∀ i, Fintype (E i)]
variable (A : ∀ i, Core (E i))

theorem available (d : Nat) :
    ∃ n : Nat, ∃ i, ∃ x : E i → Nat, Fits (A i) d x ∧ cost x = n := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨_,i,_,fits_const (A i) d,rfl⟩

def optimum (d : Nat) := Nat.find (available A d)

theorem attains (d : Nat) :
    ∃ i, ∃ x : E i → Nat, Fits (A i) d x ∧ cost x = optimum A d :=
  Nat.find_spec (available A d)

theorem least {i : ι} {d : Nat} {x : E i → Nat} (hx : Fits (A i) d x) :
    optimum A d ≤ cost x :=
  Nat.find_min' (available A d) ⟨i,x,hx,rfl⟩

theorem attains_capped (d : Nat) :
    ∃ i, ∃ x : E i → Nat, Fits (A i) d x ∧ cost x = optimum A d ∧ ∀ e, x e ≤ d := by
  obtain ⟨i,x,hx,eq⟩ := attains A d
  have fit := fits_cap hx
  exact ⟨i,_,fit,le_antisymm ((cost_cap x d).trans eq.le) (least A fit),
    fun _ => min_le_right _ _⟩

theorem length_lb (d : Nat) : d ≤ optimum A d := by
  obtain ⟨i,x,hx,eq⟩ := attains A d
  exact (cost_lb hx).trans eq.le

end

end Multiplicidad.Nucleos
