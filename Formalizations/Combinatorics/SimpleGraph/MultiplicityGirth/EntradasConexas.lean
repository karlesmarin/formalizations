/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SistoleConexa
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DosEntradas18

/-!
# Teorema 9 con la cota sistólica restringida al caso conexo

Para 16 ≤ k ≤ 18 se obtiene el término principal 3g²/4, un error
O(g^(3/2)) y, para g ≥ 10¹², un error absoluto a lo sumo 13g√g.
Las dos únicas premisas clásicas son FiveLaw para grafos de rango
cinco sin puentes y ConnectedSixLaw para grafos conexos de rango
seis. Esta última se pide para todo g suficientemente grande en la
forma asintótica. El paso a componentes arbitrarias está demostrado
en SistoleConexa. No se formalizan las dos premisas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Enlace con el enunciado cuantitativo y la asintótica del artículo, sin premisas auxiliares de dispersión o empaquetamiento.

## Main results

* `error_connected`: Cota cuantitativa con la entrada sistólica conexa.
* `asymptotic_connected`: Forma asintótica del Teorema 9 con las dos entradas de rango.
-/

@[expose] public section

namespace Multiplicidad.Inferior

open Multiplicidad.Montaje Filter Asymptotics
noncomputable section

variable {g k : Nat}

theorem error_connected (hk : 16 ≤ k ∧ k ≤ 18) (lg : 10^12 ≤ g)
    (top : FiveLaw) (sys : ConnectedSixLaw g) :
    |(T k g : ℝ) - 3*(g : ℝ)^2/4| ≤ 13 * g * Real.sqrt g := by
  exact error_two_inputs hk lg top (six_of_connected sys)

theorem asymptotic_connected (hk : 16 ≤ k ∧ k ≤ 18) (top : FiveLaw)
    (sys : ∀ᶠ g : Nat in atTop, ConnectedSixLaw g) :
    (fun g : Nat => (T k g : ℝ) - 3*(g : ℝ)^2/4) =O[atTop]
      (fun g : Nat => (g : ℝ)^((3:ℝ)/2)) := by
  exact asymptotic_two_inputs hk top (sys.mono fun _ h => six_of_connected h)

end

end Multiplicidad.Inferior
