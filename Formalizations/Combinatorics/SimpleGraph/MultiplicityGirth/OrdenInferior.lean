/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Combinatorics.SimpleGraph.MultiplicityGirth.RangoAsintotico

/-!
# Cierre cuantitativo de la estimación inferior para dieciséis a dieciocho caminos

Se formaliza el argumento aritmético para 16≤k≤18 cuando n≤g² y
g≥10¹². Se parte de las dos estimaciones de rango Sparse para la unión y el
grafo variable, de la cota m≥3g y de la desigualdad de empaquetamiento
qg≤2n+m√m, además de las restricciones de cuotas y omisiones. Se obtienen
m≤8g, b≤4096 y 3g²≤4n+49g√g. Son implicaciones cuantificadas en las
magnitudes reales, sin presuponer la cota que se quiere concluir.
Faltan aquí las justificaciones gráficas de los datos de entrada.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Cierre de la iteración de rangos del argumento de empaquetamiento del artículo.

## Main results

* `rough_linear`: Primera cota lineal m≤8g.
* `lower_order`: Conclusión inferior con constantes explícitas y rango acotado.
* `two_sided`: Cota para el error respecto de 3g²/4, dada también la cota superior.
-/

@[expose] public section

namespace Multiplicidad.Inferior

open Real

/-- Datos de las dos cotas de rango, recuento de omisiones, cuotas y geometría. -/
structure Counts (g n m b q M B : ℝ) : Prop where
  quad : n ≤ g^2
  enough : 3*g ≤ m
  subset : m ≤ M
  upper : M ≤ 18*n
  uRank : B ≤ M
  hRank : b ≤ m
  omitted : m ≤ 18*B
  count : m ≤ 2*q + 2 + 3*b
  pack : q*g ≤ 2*n + m*√m
  sparseU : Sparse g M B
  sparseH : Sparse g m b

variable {g n m b q M B : ℝ}

theorem rough_linear (lg : 10^12 ≤ g) (h : Counts g n m b q M B) : m ≤ 8*g := by
  have hg : 0 < g := by linarith
  have gm : g ≤ m := by linarith [h.enough]
  have hm := hg.le.trans gm
  have cap : M ≤ 18*g^2 := by linarith [h.quad,h.upper]
  have small := (first_edges lg (gm.trans h.subset) cap h.uRank h.sparseU h.omitted).2
  have root : √m ≤ g/8 := (sqrt_le_iff).mpr ⟨by linarith,small⟩
  have small_b := sparse_quadratic (by linarith) gm (h.subset.trans cap) h.hRank h.sparseH
  have sq : 1152*√g ≤ g := by
    nlinarith only [large_sqrt lg,sq_sqrt hg.le,sqrt_nonneg g]
  have rank : 24*(b*g) ≤ m*g := by
    linarith only [small_b,mul_le_mul_of_nonneg_left sq hm]
  have small_g : 16*g ≤ m*g := by
    have le : 16 ≤ m := by linarith only [gm,lg]
    exact mul_le_mul_of_nonneg_right le hg.le
  apply le_of_mul_le_mul_right _ hg
  linarith only [h.quad,h.pack,mul_le_mul_of_nonneg_left root hm,
    mul_le_mul_of_nonneg_right h.count hg.le,rank,small_g]

theorem lower_order (lg : 10^12 ≤ g) (h : Counts g n m b q M B) :
    m ≤ 8*g ∧ b ≤ 4096 ∧ 3*g^2 ≤ 4*n + 49*g*√g := by
  have hg : 0 < g := by linarith
  have hm := rough_linear lg h
  have hb := sparse_linear hg hm h.sparseH
  have rt : √m ≤ 3*√g := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith only [hm,sq_sqrt hg.le,hg]⟩
  have err : m*√m ≤ 24*g*√g := by
    have z : 0 ≤ m := by linarith [h.enough]
    linarith only [mul_le_mul_of_nonneg_left rt z,mul_le_mul_of_nonneg_right hm (sqrt_nonneg g)]
  have cut : 2+3*b ≤ √g := by linarith [large_sqrt lg]
  refine ⟨hm,hb,?_⟩
  linarith only [h.pack,err,mul_le_mul_of_nonneg_right h.count hg.le,
    mul_le_mul_of_nonneg_right cut hg.le,mul_le_mul_of_nonneg_right h.enough hg.le]

theorem two_sided (lg : 10^12 ≤ g) (h : Counts g n m b q M B)
    (hi : 4*n ≤ 3*g^2 + 172*g) : |n - 3*g^2/4| ≤ 13*g*√g := by
  have hg : 0 ≤ g := by linarith
  apply abs_le.mpr
  constructor
  · linarith only [(lower_order lg h).2.2,mul_nonneg hg (sqrt_nonneg g)]
  · linarith only [hi,mul_le_mul_of_nonneg_left (large_sqrt lg) hg,hg]

end Multiplicidad.Inferior
