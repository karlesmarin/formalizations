/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.PreciosIntermedios
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TestigoMoebius
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TestigoPetersen
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TestigoHeawood

/-!
# Valores de la tabla sistólica hasta rango seis y en rango ocho

Se combinan las cotas inferiores recursivas con los testigos de la escalera de Möbius, Petersen y Heawood. El resultado contiene las igualdades de los rangos uno a seis y ocho de la tabla del teorema B de Kennard, Wiemeler y Wilking.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Esta parte de la tabla no usa cotas posteriores, clasificación de grafos o hipótesis externas. No se afirma aquí el valor de los rangos siete y nueve.

## Main results

* `five_exact`: Coste exacto c₅=8/3
* `six_exact`: Coste exacto c₆=3
* `eight_exact`: Coste exacto c₈=7/2
* `first_six`: Tabla exacta desde el rango uno hasta el rango seis
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Sistole
noncomputable section

theorem five_exact : c 5 = 8/3 :=
  le_antisymm mobius_upper five_price

theorem six_exact : c 6 = 3 := by
  refine le_antisymm petersen_upper ?_
  simpa using (price_test (by decide : 0 < 6) 3).mpr (six_test.mp six_bound)

theorem eight_exact : c 8 = 7/2 :=
  le_antisymm heawood_upper eight_price

theorem first_six :
    c 1 = 1 ∧ c 2 = 3/2 ∧ c 3 = 2 ∧ c 4 = 9/4 ∧ c 5 = 8/3 ∧ c 6 = 3 :=
  ⟨one_c,two_exact,three_exact,four_exact,five_exact,six_exact⟩

end

end Multiplicidad.KWW
