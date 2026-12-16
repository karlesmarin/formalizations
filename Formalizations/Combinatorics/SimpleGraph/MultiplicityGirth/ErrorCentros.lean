/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RangoAsintotico
public import Mathlib.Tactic.Ring

/-!
# Estimación del orden a partir de acordes y centros

Con n ≤ g² y g ≥ 10¹² se combina la cota m² ≤ 700²g³ con
cg ≤ 5m y b ≤ c²+c. Primero se obtiene una cota proporcional para b
respecto de m. Las cuotas y el empaquetamiento dan después m ≤ 8g, de
donde c ≤ 40. Resultan la misma cota para b y el mismo término de
error que en la deducción por grafos dispersos. La entrada m ≥ 3g
se mantiene explícita.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Sustitución de las dos cotas numéricas de dispersión por los recuentos en el grafo ambiente y en el soporte variable.

## Main results

* `relative_rank`: Control simultáneo de la raíz de m y del término de rango.
* `order_centers`: Orden inferior con el mismo error explícito de la deducción original.
-/

@[expose] public section

namespace Multiplicidad.Dispersion

open Real Multiplicidad.Inferior

variable {g n m b q c : ℝ}

theorem relative_rank (lg : 10^12 ≤ g) (hm : 0 ≤ m) (hc : 0 ≤ c)
    (chords : m^2 ≤ 700^2*g^3) (centers : c*g ≤ 5*m) (rank : b ≤ c^2+c) :
    √m ≤ g/8 ∧ 24*(b*g) ≤ m*g := by
  have hg : 0 < g := by linarith
  have wide := large_sqrt lg
  have sq : (700*g*√g)^2 = 700^2*g^3 := by
    rw [mul_pow,sq_sqrt hg.le]
    ring
  have upper : m ≤ 700*g*√g :=
    le_of_sq_le_sq (chords.trans_eq sq.symm) (by positivity)
  have size : c ≤ 3500*√g := by
    apply le_of_mul_le_mul_right _ hg
    linarith only [centers,upper]
  have cost : 420120*√g ≤ g := by
    nlinarith only [wide,sq_sqrt hg.le,sqrt_nonneg g]
  constructor
  · apply sqrt_le_iff.mpr
    refine ⟨by linarith,?_⟩
    linarith only [upper,mul_le_mul_of_nonneg_left cost hg.le,mul_nonneg hg.le (sqrt_nonneg g)]
  · have margin : 120*(c+1) ≤ g := by linarith only [size,wide,cost]
    linarith only [mul_le_mul_of_nonneg_right rank hg.le,
      mul_le_mul_of_nonneg_right centers (show 0 ≤ c+1 by linarith),
      mul_le_mul_of_nonneg_left margin hm]

theorem order_centers (lg : 10^12 ≤ g) (quad : n ≤ g^2) (enough : 3*g ≤ m)
    (hc : 0 ≤ c) (chords : m^2 ≤ 700^2*g^3) (centers : c*g ≤ 5*m)
    (rank : b ≤ c^2+c) (count : m ≤ 2*q+2+3*b) (pack : q*g ≤ 2*n+m*√m) :
    m ≤ 8*g ∧ b ≤ 4096 ∧ 3*g^2 ≤ 4*n + 49*g*√g := by
  have hg : 0 < g := by linarith
  have hm : 0 ≤ m := by linarith
  obtain ⟨root,rel⟩ := relative_rank lg hm hc chords centers rank
  have small : 16*g ≤ m*g :=
    mul_le_mul_of_nonneg_right (by linarith) hg.le
  have lm : m ≤ 8*g := by
    apply le_of_mul_le_mul_right _ hg
    linarith only [quad,pack,mul_le_mul_of_nonneg_left root hm,
      mul_le_mul_of_nonneg_right count hg.le,rel,small]
  have lc : c ≤ 40 := by
    apply le_of_mul_le_mul_right _ hg
    linarith only [centers,lm]
  have lb : b ≤ 4096 := by nlinarith only [rank,hc,lc]
  have rt : √m ≤ 3*√g := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith only [lm,sq_sqrt hg.le,hg]⟩
  have err : m*√m ≤ 24*g*√g := by
    linarith only [mul_le_mul_of_nonneg_left rt hm,mul_le_mul_of_nonneg_right lm (sqrt_nonneg g)]
  have cut : 2+3*b ≤ √g := by linarith [large_sqrt lg]
  refine ⟨lm,lb,?_⟩
  linarith only [pack,err,mul_le_mul_of_nonneg_right count hg.le,
    mul_le_mul_of_nonneg_right cut hg.le,mul_le_mul_of_nonneg_right enough hg.le]

end Multiplicidad.Dispersion
