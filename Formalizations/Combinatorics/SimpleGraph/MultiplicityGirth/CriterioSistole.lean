/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.TraslacionGrafica

/-!
# Criterio entero de las cotas sistólicas sin pérdida por redondeo

En cada rango positivo el coste c_b se realiza como cociente L_b(d)/d para al menos una distancia entera d≥3. De ahí que una cota natural A para c_b sea equivalente a A d≤L_b(d) para todas las distancias d≥3. En rango seis esto caracteriza exactamente s(6)≤1/3.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Se usa el múltiplo 3p del periodo ya verificado para los códigos gráficos. El argumento no presupone ningún valor de la tabla de Kennard, Wiemeler y Wilking.

## Main results

* `exact_multiple`: Una distancia entera realiza exactamente la pendiente óptima
* `price_test`: Equivalencia entre el coste real y todas las cotas enteras
* `six_test`: Caracterización discreta del único insumo escalar para dieciocho caminos
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Longitudes Multiplicidad.Sistole
noncomputable section

variable {b : Nat}

theorem exact_multiple (hb : 0 < b) :
    ∃ d : Nat, 3 ≤ d ∧ (L b d : ℝ) = c b * d := by
  obtain ⟨p,s,_,hp,_,_,eq,_,mult,_⟩ := discrete hb
  have large : 3 ≤ p*3 := by omega
  refine ⟨p*3,large,?_⟩
  rw [mult 3 large,Nat.cast_mul,Nat.cast_mul,← mul_assoc,eq,div_mul_cancel₀ _ (by exact_mod_cast hp.ne')]

theorem price_test (hb : 0 < b) (A : Nat) :
    (A : ℝ) ≤ c b ↔ ∀ d : Nat, 3 ≤ d → A*d ≤ L b d := by
  constructor
  · intro h d _
    have hi := (mul_le_mul_of_nonneg_right h
      (Nat.cast_nonneg d : (0 : ℝ) ≤ d)).trans (code_lower hb d)
    exact_mod_cast hi
  intro h
  obtain ⟨d,hd,eq⟩ := exact_multiple hb
  apply le_of_mul_le_mul_right _ (by exact_mod_cast (show 0 < d by omega) : (0 : ℝ) < d)
  rw [← eq]
  exact_mod_cast h d hd

theorem six_test :
    systole 6 ≤ 1/3 ↔ ∀ d : Nat, 3 ≤ d → 3*d ≤ L 6 d := by
  have equiv : systole 6 ≤ 1/3 ↔ (↑(3 : Nat) : ℝ) ≤ c 6 := by
    norm_num only [Nat.cast_ofNat]
    rw [c,← one_div,le_div_iff₀ (by norm_num : (0 : ℝ) < 3),
      le_div_iff₀ (systole_pos (by decide)),mul_comm]
  exact equiv.trans (price_test (by decide : 0 < 6) 3)

end

end Multiplicidad.KWW
