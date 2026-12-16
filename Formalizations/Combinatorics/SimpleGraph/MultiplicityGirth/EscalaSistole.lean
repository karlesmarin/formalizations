/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CriterioSistole
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.CicloCorto

/-!
# Criterio racional y recuento de coste en las reducciones sistólicas

Se permite comparar c_b con una fracción A/C mediante la desigualdad A≤C c_b. El múltiplo exacto de la longitud mínima traduce esa condición en desigualdades enteras para d≥3. La cota se transporta al peso residual y al caso de lazo o paralelas de la reducción cúbica.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Extensión de los recuentos del lema 2.4 de Kennard, Wiemeler y Wilking a los precios fraccionarios de su tabla. Las conclusiones no usan división cuando C es cero. Los pesos admiten ceros y los grafos residuales pueden perder la conexidad.

## Main results

* `scaled_test`: Caracterización de A≤C c_b mediante longitudes enteras
* `scaled_residual`: Cota del peso escalado al eliminar un conjunto de aristas
* `scaled_short`: Un ciclo de una o dos aristas aporta al menos C d al recuento escalado
-/

@[expose] public section

namespace Multiplicidad.KWW

open Multiplicidad.Subdivision Multiplicidad.Longitudes Multiplicidad.Nucleos Multiplicidad.Sistole
open scoped Classical
noncomputable section

variable {b d m : Nat}

theorem scaled_test (hb : 0 < b) (A C : Nat) :
    (A : ℝ) ≤ C*c b ↔ ∀ d : Nat, 3 ≤ d → A*d ≤ C*L b d := by
  constructor
  · intro h d _
    have hi := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    rw [mul_assoc] at hi
    have low := hi.trans (mul_le_mul_of_nonneg_left (code_lower hb d) (Nat.cast_nonneg C))
    exact_mod_cast low
  intro h
  obtain ⟨d,hd,eq⟩ := exact_multiple hb
  apply le_of_mul_le_mul_right _ (by exact_mod_cast (show 0 < d by omega) : (0 : ℝ) < d)
  rw [mul_assoc,← eq]
  exact_mod_cast h d hd

variable {V E : Type} [Fintype V] [Fintype E] {G : Multi V E}
variable {w : E → Nat} {K R : Finset E} {a A C : Nat}

theorem scaled_residual (state : Realizes G b d m w) (hd : 3 ≤ d) (h : Forces G K R)
    (room : K.card + a ≤ b) (ha : 0 < a) (hc : (A : ℝ) ≤ C*c a) :
    C*(∑ i ∈ R, w i) + A*d ≤ C*m := by
  have loss := rank_remains h
  rw [realized_rank state.1] at loss
  have r : a ≤ rank (remains G R) := by omega
  have rest : Realizes (remains G R) (rank (remains G R)) d (cost (keep R w)) (keep R w) :=
    ⟨word_count _,remaining_distance state.2.1 R,rfl⟩
  have le := hc.trans (mul_le_mul_of_nonneg_left (c_mono ha r) (Nat.cast_nonneg C))
  have low := (scaled_test (ha.trans_le r) A C).mp le d hd
  have fit := low.trans (Nat.mul_le_mul_left C
    ((length_minimum (ha.trans_le r) d).2 (integer_length hd rest)))
  have eq : (∑ i ∈ R, w i) + cost (keep R w) = m := (sum_keep R w).trans state.2.2
  rw [← eq,Nat.mul_add]
  exact Nat.add_le_add_left fit _

theorem scaled_short (bad : ¬ Simple G) (state : Realizes G b d m w) (hd : 3 ≤ d)
    (room : 2+a ≤ b) (ha : 0 < a) (hc : (A : ℝ) ≤ C*c a) : (A+C)*d ≤ C*m := by
  obtain ⟨T,small,high⟩ := short_cycle bad state.2.1
  have forces : Forces G T T := fun _ _ z => z
  have low := scaled_residual state hd forces (by omega : T.card + a ≤ b) ha hc
  rw [Nat.add_mul,Nat.add_comm]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left C high) _).trans low

end

end Multiplicidad.KWW
