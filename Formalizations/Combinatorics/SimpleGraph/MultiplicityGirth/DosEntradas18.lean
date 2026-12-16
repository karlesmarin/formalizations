/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.DispersionCaminos
public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.ErrorAsintotico

/-!
# Teorema 9 con dos entradas clásicas

Para 16 ≤ k ≤ 18 se demuestra el término principal 3g²/4 con error
O(g^(3/2)) y, para g ≥ 10¹², error absoluto a lo sumo 13g√g. Solo se
usan como hipótesis externas la alternativa de rango cinco sin puentes
y la cota sistólica de rango seis, incluidas sus componentes. La segunda
se pide para todo g suficientemente grande en el resultado asintótico.
No se presupone la estimación de grafos dispersos ni un modelo métrico.
Las entradas restantes están expresadas como premisas y no como axiomas.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Cierre de la estimación de dispersión para la familia de caminos del Teorema 9. Método alternativo al recurso bibliográfico del artículo.

## Main results

* `error_two_inputs`: Error explícito a partir de las dos entradas de rango.
* `asymptotic_two_inputs`: Término principal y orden de error sin premisa de dispersión.
-/

@[expose] public section

namespace Multiplicidad.Inferior

open SimpleGraph Multiplicidad.Montaje Multiplicidad.Dispersion Filter Asymptotics
open scoped ENat Classical
noncomputable section

variable {g k : Nat}

theorem error_two_inputs (hk : 16 ≤ k ∧ k ≤ 18) (lg : 10^12 ≤ g)
    (top : FiveLaw) (sys : SixLaw g) :
    |(T k g : ℝ) - 3*(g : ℝ)^2/4| ≤ 13 * g * Real.sqrt g := by
  obtain ⟨hit,_,high⟩ := upper_eighteen (by omega : 3 ≤ g) hk.2
  obtain ⟨V,fin,de,G,u,v,p,ord,_,gir,ham,inj⟩ := hit
  let _ : Finite V := fin
  let _ : DecidableEq V := de
  let _ : Fintype V := Fintype.ofFinite V
  have cap : Nat.card V ≤ g^2 := by
    rw [ord]
    have aux := Nat.mul_le_mul_right g (show 172 ≤ g by omega)
    rw [Nat.mul_assoc] at high
    rw [sq]
    omega
  have enough := min_edges top sys p ham inj (by simpa using hk.1) gir
  let i : Fin k := ⟨0,by omega⟩
  have low := (order_from_paths p ham i (by simpa using hk.2) gir lg cap enough).2.2
  rw [ord] at low
  have up : 4*(T k g : ℝ) ≤ 3*(g : ℝ)^2 + 172*g := by
    rw [sq]
    rw [Nat.mul_assoc] at high
    exact_mod_cast high
  have h : 0 ≤ (g : ℝ) := by positivity
  have lin := large_sqrt (by exact_mod_cast lg : 10^12 ≤ (g : ℝ))
  apply abs_le.mpr
  constructor
  · linarith only [low,mul_nonneg h (Real.sqrt_nonneg g)]
  · linarith only [up,mul_le_mul_of_nonneg_left lin h,h]

theorem asymptotic_two_inputs (hk : 16 ≤ k ∧ k ≤ 18) (top : FiveLaw)
    (sys : ∀ᶠ g : Nat in atTop, SixLaw g) :
    (fun g : Nat => (T k g : ℝ) - 3*(g : ℝ)^2/4) =O[atTop]
      (fun g : Nat => (g : ℝ)^((3:ℝ)/2)) := by
  apply isBigO_iff.mpr
  refine ⟨13,?_⟩
  filter_upwards [eventually_ge_atTop (10^12 : Nat),sys] with g lg six
  have h := error_two_inputs hk lg top six
  have pos : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  simp only [Real.norm_eq_abs]
  rw [abs_of_pos (Real.rpow_pos_of_pos pos _),show (3:ℝ)/2 = 1+1/2 by norm_num,
    Real.rpow_add pos,Real.rpow_one,← Real.sqrt_eq_rpow,← mul_assoc]
  exact h

end

end Multiplicidad.Inferior
