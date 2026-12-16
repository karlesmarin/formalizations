/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TechoCodigo
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.UnaEntrada18

/-!
# Una sola constante sistólica para la asintótica de dieciocho caminos

La única entrada externa de esta deducción es s(6)≤1/3, la mitad necesaria de la igualdad de Kennard, Wiemeler y Wilking para el máximo sistólico de rango seis. Se deduce 3g≤m en todo grafo conexo de rango seis y se aplica la formalización previa del error para k entre 16 y 18.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La constante se expresa como supremo sobre grafos simples conexos ponderados. No se prueba aquí el valor de la tabla externa, ni se solicita una hipótesis para cada g.

## Main results

* `six_cost`: 3≤c₆ a partir de la cota escalar
* `six_graphs`: Consecuencia para todo grafo conexo de rango seis
* `error_scalar`: Cota cuantitativa del error con la sola constante
* `asymptotic_scalar`: Asintótica a partir del caso escalar de la sístole de rango seis
-/

@[expose] public section

namespace Multiplicidad.Sistole

open SimpleGraph Multiplicidad.Longitudes Multiplicidad.Montaje Multiplicidad.Inferior
open Filter Asymptotics
open scoped ENat Classical
noncomputable section

variable {k g : Nat} (h : systole 6 ≤ 1/3)
include h

theorem six_cost : 3 ≤ c 6 := by
  rw [c,← one_div,le_div_iff₀ (systole_pos (by decide)),mul_comm]
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mp h

theorem six_graphs (g : Nat) : ConnectedSixLaw g := by
  intro V fin H conn size gir
  have fit : Nat.card H.edgeSet ∈ Lengths 6 g := by
    have le : Nat.card V + 6 - 1 ≤ Nat.card H.edgeSet := by omega
    simpa only [le_antisymm le (by omega)] using span_plus conn gir le (by decide)
  have low := (mul_le_mul_of_nonneg_right (six_cost h)
    (Nat.cast_nonneg g : (0 : ℝ) ≤ g)).trans (size_lower (by decide) fit)
  exact_mod_cast low

theorem error_scalar (hk : 16 ≤ k ∧ k ≤ 18) (lg : 10^12 ≤ g) :
    |(T k g : ℝ) - 3*(g : ℝ)^2/4| ≤ 13 * g * Real.sqrt g :=
  error_one_input hk lg (six_graphs h g)

theorem asymptotic_scalar (hk : 16 ≤ k ∧ k ≤ 18) :
    (fun g : Nat => (T k g : ℝ) - 3*(g : ℝ)^2/4) =O[atTop]
      (fun g : Nat => (g : ℝ)^((3:ℝ)/2)) :=
  asymptotic_one_input hk (Eventually.of_forall (six_graphs h))

end

end Multiplicidad.Sistole
