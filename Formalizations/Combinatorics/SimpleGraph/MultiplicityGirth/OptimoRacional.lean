/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.FilasRacionales
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CaraExtrema
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DenominadorNucleos

/-!
# El programa real de todo núcleo tiene un óptimo racional

En un núcleo finito con familia de ciclos no vacía y sin ciclo vacío, un mínimo extremo tiene coordenadas racionales. Al limpiar denominadores se obtiene un certificado entero óptimo en todas las distancias. Se demuestra que cualquier certificado de ese tipo expresa el precio real exacto, y la periodicidad queda establecida para toda familia finita no vacía de núcleos.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. La prueba es por una solución extrema y una inversa racional de la matriz de restricciones. La periodicidad de grafos simples exige además la realización de las soluciones enteras como grafos.

## Main results

* `rational_minimum`: Existencia incondicional del minimizador racional por núcleo
* `scaled_minimum`: Existencia del certificado entero de precio exacto
* `scaled_price`: Identidad del coste real con cualquier certificado entero óptimo
* `prices_exist`: Certificados de precios compatibles para una familia finita no vacía
* `finite_period`: Periodicidad del modelo finito sin hipótesis de certificados
-/

@[expose] public section

namespace Multiplicidad.Nucleos

open scoped Classical
noncomputable section

variable {E : Type} [Fintype E] {A : Core E} {q : Nat} {x : E → Nat}

theorem rational_minimum (A : Core E) :
    ∃ z, Allows A z ∧ RationalPoint z ∧ cost z = price A := by
  obtain ⟨z,hz⟩ := extreme_minimum A
  exact ⟨z,hz.1.1.1,determined_rational (fun _ dir => unique_direction hz dir),hz.1.2⟩

theorem scaled_minimum (A : Core E) :
    ∃ q x, Optimal A q x ∧ price A = (↑(cost x) : ℝ) / q := by
  obtain ⟨z,hz,rat,eq⟩ := rational_minimum A
  exact rational_to_optimal hz rat eq

theorem scaled_price (hx : Optimal A q x) : price A = (↑(cost x) : ℝ) / q := by
  obtain ⟨r,y,hy,pr⟩ := scaled_minimum A
  have eq : cost y * q = cost x * r := by
    refine le_antisymm ?_ ?_
    · exact (hy.2.2 _ _ hx.2.1).trans_eq (Nat.mul_comm _ _)
    · exact (hx.2.2 _ _ hy.2.1).trans_eq (Nat.mul_comm _ _)
  rw [pr,div_eq_div_iff (by exact_mod_cast hy.1.ne') (by exact_mod_cast hx.1.ne')]
  exact_mod_cast eq

variable {ι : Type} [Fintype ι] [Nonempty ι] {F : ι → Type} [∀ i, Fintype (F i)]
variable (K : ∀ i, Core (F i))

theorem prices_exist : ∃ p s, Nonempty (Prices K p s) := by
  apply common_prices
  intro i
  obtain ⟨d,w,h,_⟩ := scaled_minimum (K i)
  exact ⟨d,w,h⟩

theorem finite_period : ∃ p s, Period (optimum K) p s := by
  obtain ⟨p,s,⟨P⟩⟩ := prices_exist K
  exact ⟨p,s,periodic P⟩

end

end Multiplicidad.Nucleos
