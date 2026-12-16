/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.EmpaquetamientoExacto
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Casos18

/-!
# Teorema 9 a partir de las tres entradas clásicas

Para 16 ≤ k ≤ 18 se demuestra la estimación bilateral del orden
mínimo de caminos hamiltonianos con extremos comunes y el término
O(g^(3/2)). El empaquetamiento se obtiene de cada familia admisible.
Las hipótesis externas son FiveLaw (alternativa de caras o de obstrucción
de Kuratowski a rango cinco sin puentes), SixLaw (caso de rango seis
de la cota sistólica) y SparseLaw (estimación de grafos dispersos).
Las dos cotas numéricas se necesitan para g suficientemente grande.
No se añaden axiomas ni se suponen las desigualdades internas del artículo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Enlace del empaquetamiento exacto con la estimación explícita de orden. Los tres resultados clásicos permanecen como premisas.

## Main results

* `packing_all`: Se elimina la premisa de empaquetamiento para cualquier k positivo.
* `error_eighteen`: Error explícito bajo las tres entradas para g≥10¹².
* `theorem_eighteen`: Término principal 3g²/4 y error de orden g^(3/2) bajo las entradas clásicas.
-/

@[expose] public section

namespace Multiplicidad.Inferior

open SimpleGraph Multiplicidad.Montaje Filter Asymptotics
open scoped ENat Classical
noncomputable section

variable {k g : Nat}

theorem packing_all (hk : 0 < k) (hg : 3 ≤ g) : FamilyPacking k g := by
  intro V fin de G u v p _ _ gir hp _ _
  let i : Fin k := ⟨0,hk⟩
  exact ⟨i,path_packed hg gir p hp i⟩

theorem error_eighteen (hk : 16 ≤ k ∧ k ≤ 18) (lg : 10^12 ≤ g)
    (top : FiveLaw) (sys : SixLaw g) (sp : SparseLaw g) :
    |(T k g : ℝ) - 3*(g : ℝ)^2/4| ≤ 13 * g * Real.sqrt g :=
  error_from_cases hk lg top sys sp (packing_all (by omega) (by omega))

theorem theorem_eighteen (hk : 16 ≤ k ∧ k ≤ 18) (top : FiveLaw)
    (sys : ∀ᶠ g : Nat in atTop, SixLaw g)
    (sp : ∀ᶠ g : Nat in atTop, SparseLaw g) :
    (fun g : Nat => (T k g : ℝ) - 3*(g : ℝ)^2/4) =O[atTop]
      (fun g : Nat => (g : ℝ)^((3:ℝ)/2)) := by
  apply asymptotic_from_cases hk top sys sp
  filter_upwards [eventually_ge_atTop (3 : Nat)] with g hg
  exact packing_all (by omega) hg

end

end Multiplicidad.Inferior
