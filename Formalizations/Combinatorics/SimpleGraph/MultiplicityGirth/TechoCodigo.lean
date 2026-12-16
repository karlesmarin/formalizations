/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PrecioSistolico
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RecorteSistole
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CosteComparacion
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.LongitudUno
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Techo sistólico de la longitud y comparación de costes

Se deduce la cota entera por techo de c_b d para la longitud mínima de los códigos de ciclos. En rango uno se calcula c₁=1 y se obtiene el paso uno desde d=3. La familia theta da c_b≤(b+1)/2, y el ejemplo K₃,₃ con brazos añadidos separa estrictamente ambos costes para todo b≥4.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La cota general usa el supremo sobre grafos simples conexos ponderados. La separación en rango al menos cuatro no identifica el óptimo global ni emplea la tabla de Kennard, Wiemeler y Wilking.

## Main results

* `ceiling_lower`: Cota redondeada válida para todo rango positivo y toda distancia
* `one_c`: Cálculo exacto c₁=1
* `one_prediction`: Las dos cotas y la periodicidad de rango uno
* `strict_planar_gap`: Cota estricta por debajo del coste plano en todo rango desde cuatro
-/

@[expose] public section

namespace Multiplicidad.Sistole

open SimpleGraph Multiplicidad.Betti Multiplicidad.Planar Multiplicidad.Longitudes
open scoped ENat Classical
noncomputable section

variable {b d : Nat}

theorem ceiling_lower (hb : 0 < b) (d : Nat) : ⌈c b * d⌉₊ ≤ L b d :=
  Nat.ceil_le.mpr (code_lower hb d)

theorem one_c : c 1 = 1 := by
  have v := unit_value (b := 1) (by decide) (length_minimum (by decide) 3).1
  have le := systole_upper (by decide : 0 < 1) v.2
  rw [one_length (by decide)] at le
  have h : 1 ≤ systole 1 := by norm_num at le; exact le
  rw [c,le_antisymm (systole_le_one (by decide)) h,inv_one]

theorem one_prediction (hd : 3 ≤ d) :
    ⌈c 1 * d⌉₊ ≤ L 1 d ∧ (L 1 d : ℝ) ≤ c 1 * 1 * ⌈(d : ℝ) / 1⌉₊ ∧
    (L 1 (d+1) : ℝ) = L 1 d + 1 * c 1 := by
  refine ⟨ceiling_lower (by decide) d,?_,?_⟩
  · simp [one_c,one_length hd]
  · simp [one_c,one_step hd]

theorem theta_upper (hb : 0 < b) : c b ≤ ((b : ℝ)+1)/2 := by
  have h := size_lower hb (theta_member hb 4 0 (by decide))
  push_cast at h
  linarith

theorem comparison_upper (k : Nat) : c (k+4) ≤ 9/4+(k : ℝ)/2 := by
  have h := cost_upper (Comparison.connected k) (by rw [Comparison.rank]; omega)
  rw [Comparison.rank] at h
  exact h.trans (Comparison.cheap k)

theorem strict_planar_gap (hb : 4 ≤ b) : c b < ((b : ℝ)+1)/2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hb
  have h := (Comparison.compare k).2.2
  rw [Comparison.rank] at h
  exact lt_of_le_of_lt (comparison_upper k) h

end

end Multiplicidad.Sistole
