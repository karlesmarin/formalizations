/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.AristasMinimas
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ErrorAsintotico

/-!
# Cota inferior de dieciocho caminos con hipótesis separadas

Para k entre 16 y 18 se conectan las tres ramas del recuento por
rangos con la estimación bilateral del orden mínimo. La hipótesis de
empaquetamiento solo se pide para grafos de orden n ≤ g² y m ≥ 3g
aristas variables. Los extremos de los caminos son los mismos y distintos.
El resultado asintótico requiere la alternativa de rango cinco y,
para todo g suficientemente grande, la estimación de rango seis, la cota
de grafos dispersos y la desigualdad de empaquetamiento. Ninguna de estas
cuatro premisas se declara como axioma.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Interfaz condicional del Teorema 9 con los cuantificadores completos.

## Main results

* `inputs_from_cases`: Deducción de las entradas inferiores separando recuento y empaquetamiento.
* `error_from_cases`: Error explícito para g ≥ 10¹² bajo las cuatro premisas.
* `asymptotic_from_cases`: Orden principal del Teorema 9 bajo esas premisas.
-/

@[expose] public section

namespace Multiplicidad.Inferior

open SimpleGraph Multiplicidad.Betti Multiplicidad.Montaje Filter Asymptotics
open scoped ENat Classical
noncomputable section

def FamilyPacking (k g : Nat) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (u v : V)
    (p : Fin k → G.Walk u v), Nat.card V ≤ g^2 → u ≠ v → (g : ℕ∞) ≤ G.egirth →
      (∀ i, (p i).IsHamiltonian) → Function.Injective (routeSets p) →
        3*g ≤ Nat.card (variableGraph (routeSets p)).edgeSet →
        ∃ i, Packed (routeSets p) g i

variable {g k : Nat}

theorem inputs_from_cases (many : 16 ≤ k) (top : FiveLaw) (sys : SixLaw g)
    (pack : FamilyPacking k g) : LowerInputs k g := by
  intro V fin de G u v p bound diff gir hp inj
  have enough := min_edges top sys p hp inj (by simpa using many) gir
  exact ⟨enough,pack V G u v p bound diff gir hp inj enough⟩

theorem error_from_cases (hk : 16 ≤ k ∧ k ≤ 18) (lg : 10^12 ≤ g)
    (top : FiveLaw) (sys : SixLaw g) (sp : SparseLaw g) (pack : FamilyPacking k g) :
    |(T k g : ℝ) - 3*(g : ℝ)^2/4| ≤ 13 * g * Real.sqrt g :=
  explicit_error hk.2 lg sp (inputs_from_cases hk.1 top sys pack)

theorem asymptotic_from_cases (hk : 16 ≤ k ∧ k ≤ 18) (top : FiveLaw)
    (sys : ∀ᶠ g : Nat in atTop, SixLaw g)
    (sp : ∀ᶠ g : Nat in atTop, SparseLaw g)
    (pack : ∀ᶠ g : Nat in atTop, FamilyPacking k g) :
    (fun g : Nat => (T k g : ℝ) - 3*(g : ℝ)^2/4) =O[atTop]
      (fun g : Nat => (g : ℝ)^((3:ℝ)/2)) := by
  apply asymptotic_eighteen hk sp
  filter_upwards [sys,pack] with g r p
  exact inputs_from_cases hk.1 top r p

end

end Multiplicidad.Inferior
