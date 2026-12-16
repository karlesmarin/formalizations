/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.SistoleNueve
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.MaximoSistole

/-!
# Proposición sistólica con la tabla de los nueve primeros rangos

Para cualquier grafo simple finito de primer número de Betti positivo y cintura al menos g, la cardinalidad de sus aristas es al menos c_b g. Aquí c_b es la inversa del máximo de la sístole de un grafo conexo de rango b con longitudes reales no negativas y masa uno. Se prueban las nueve igualdades de la tabla. El grafo al que se aplica la cota puede ser desconectado.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Proposición sistólica del manuscrito. Los valores publicados corresponden al teorema B de Kennard, Wiemeler y Wilking. No se afirman fórmulas explícitas para rangos superiores a nueve.

## Main results

* `first_nine`: Tabla de c_b para b de uno a nueve.
* `systolic_proposition`: Cota general, máximo alcanzado y tabla en una formulación conjunta.
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Betti Multiplicidad.Sistole
open scoped ENat Classical
noncomputable section

theorem first_nine :
    c 1 = 1 ∧ c 2 = 3/2 ∧ c 3 = 2 ∧ c 4 = 9/4 ∧ c 5 = 8/3 ∧ c 6 = 3 ∧
    c 7 = 10/3 ∧ c 8 = 7/2 ∧ c 9 = 4 :=
  ⟨one_c,two_exact,three_exact,four_exact,five_exact,six_exact,seven_exact,eight_exact,nine_exact⟩

theorem systolic_proposition :
    (∀ (V : Type) [Fintype V] (H : SimpleGraph V) (g : Nat),
      0 < betti H → (g : ℕ∞) ≤ H.egirth → c (betti H)*g ≤ (Nat.card H.edgeSet : ℝ)) ∧
    (∀ b : Nat, 0 < b → IsGreatest (values b) (systole b) ∧ c b = (systole b)⁻¹) ∧
    c 1 = 1 ∧ c 2 = 3/2 ∧ c 3 = 2 ∧ c 4 = 9/4 ∧ c 5 = 8/3 ∧ c 6 = 3 ∧
    c 7 = 10/3 ∧ c 8 = 7/2 ∧ c 9 = 4 :=
  ⟨fun _ _ _ _ hb hg => systolic hb hg,fun _ hb => ⟨systole_max hb,rfl⟩,first_nine⟩

end

end Multiplicidad.KWW
