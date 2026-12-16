/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.NucleoReal
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CosteEscalado
public import Mathlib.Algebra.BigOperators.Field

/-!
# De los pesos enteros de un núcleo a su problema real

Para un denominador positivo d las longitudes enteras cumplen todas las restricciones de ciclo a distancia d precisamente cuando sus cocientes por d son admisibles en el problema real. Se calcula el coste reescalado y se obtiene de un minimizador reescalado el certificado entero para todas las distancias.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La cota de coste también cubre la distancia cero por separado. La existencia de coordenadas racionales se deja para el paso siguiente.

## Main results

* `fits_rescale`: Equivalencia entre las restricciones enteras y la normalización real
* `price_lower`: Cota real inferior para todo vector admisible entero
* `integer_certificate`: Un óptimo normalizado da el certificado entero de todos los costes
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open scoped Classical

variable {E : Type} {A : Core E} {x : E → Nat} {q d : Nat}
noncomputable section

def rescale (d : Nat) (x : E → Nat) (e : E) : ℝ := x e / (d : ℝ)

theorem rescale_sum (d : Nat) (x : E → Nat) (C : Finset E) :
    (∑ e ∈ C, rescale d x e) = (↑(∑ e ∈ C, x e) : ℝ) / d := by
  simp only [rescale,← Finset.sum_div,Nat.cast_sum]

theorem fits_rescale (hd : 0 < d) : Fits A d x ↔ Allows A (rescale d x) := by
  have pos : (0 : ℝ) < d := by exact_mod_cast hd
  have eq (C : Finset E) : 1 ≤ ∑ e ∈ C, rescale d x e ↔ d ≤ ∑ e ∈ C, x e := by
    rw [rescale_sum,le_div_iff₀ pos,one_mul]
    exact Nat.cast_le
  exact ⟨fun h => ⟨fun e => div_nonneg (Nat.cast_nonneg _) pos.le,
    fun C hC => (eq C).mpr (h C hC)⟩,fun h C hC => (eq C).mp (h.2 C hC)⟩

variable [Fintype E]

theorem price_lower (hx : Fits A d x) : price A * d ≤ (↑(cost x) : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have low := (real_minimum A).2 _ ((fits_rescale hd).mp hx)
  unfold cost at low ⊢
  rw [rescale_sum] at low
  exact (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mp low

theorem integer_certificate (hq : 0 < q) (hx : Allows A (rescale q x))
    (eq : cost (rescale q x) = price A) : Optimal A q x := by
  refine ⟨hq,(fits_rescale hq).mpr hx,?_⟩
  intro d y hy
  have low := price_lower hy
  rw [← eq, cost, rescale_sum, div_mul_eq_mul_div] at low
  have h := (div_le_iff₀ (by exact_mod_cast hq : (0 : ℝ) < q)).mp low
  rw [mul_comm (↑(cost y) : ℝ)] at h
  exact_mod_cast h

end

end Multiplicidad.Nucleos
