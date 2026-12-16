/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SistoleRangoSeis
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SistoleDieciocho
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.Margen18

/-!
# Teorema de dieciocho caminos sin premisas de entrada

Se obtiene la ley conexa de rango seis para toda cintura natural y el error explícito para 16≤k≤18 y g≥10^12. Para esos k el mínimo T_k(g) es 3g²/4 más un término O(g^(3/2)). Para 1≤k≤18 y g≥5 se incluye el testigo y la cota superior 4T_k(g)≤3g²+104g+253.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Se enlazan los argumentos verificados de rango seis, cuotas fijas, empaquetamiento, dispersión y la construcción de los dieciocho caminos. Las familias son de caminos hamiltonianos con extremos comunes y conjuntos de aristas distintos. El límite se toma por las cinturas naturales.

## Main results

* `connected_six`: Cota de 3g aristas en grafos conexos de rango seis
* `eighteen_error`: Cota explícita del error a partir de 10^12
* `eighteen_asymptotic`: Orden O(g^(3/2)) para el error de T_k(g)
* `eighteen`: Teorema completo con los dos rangos de k del artículo
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Sistole Multiplicidad.Inferior Multiplicidad.Montaje
open Filter Asymptotics
noncomputable section

variable {k g : Nat}

theorem connected_six (g : Nat) : ConnectedSixLaw g :=
  six_graphs six_bound g

theorem eighteen_error (hk : 16 ≤ k ∧ k ≤ 18) (lg : 10^12 ≤ g) :
    |(T k g : ℝ) - 3*(g : ℝ)^2/4| ≤ 13 * g * Real.sqrt g :=
  error_scalar six_bound hk lg

theorem eighteen_asymptotic (hk : 16 ≤ k ∧ k ≤ 18) :
    (fun g : Nat => (T k g : ℝ) - 3*(g : ℝ)^2/4) =O[atTop]
      (fun g : Nat => (g : ℝ)^((3:ℝ)/2)) :=
  asymptotic_scalar six_bound hk

theorem eighteen :
    (∀ k : Nat, 16 ≤ k ∧ k ≤ 18 →
      (fun g : Nat => (T k g : ℝ) - 3*(g : ℝ)^2/4) =O[atTop]
        (fun g : Nat => (g : ℝ)^((3:ℝ)/2))) ∧
    (∀ g k : Nat, 5 ≤ g → 1 ≤ k ∧ k ≤ 18 →
      T k g ∈ feasible k g ∧ 4 * T k g ≤ 3*g*g + 104*g + 253) := by
  refine ⟨fun _ h => eighteen_asymptotic h,?_⟩
  intro g k hg hk
  have bound := upper_two hg hk.2
  exact ⟨bound.1,bound.2.2⟩

end

end Multiplicidad.KWW
