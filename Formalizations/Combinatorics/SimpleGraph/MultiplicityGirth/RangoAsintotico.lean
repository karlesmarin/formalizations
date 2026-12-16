/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Uso cuantitativo de la estimación de rango en la cota inferior

Para parámetros no negativos se toma como hipótesis la estimación
R g ≤ 4 E log R cuando R ≥ 2, con logaritmo natural. Es el uso de
Bollobás y Szemerédi indicado en Kennard, Wiemeler y Wilking,
arXiv 2212.08152v2, observación 0.1. Bajo esta hipótesis se controla
primero el rango cuando E ≤ 18g² y después se acota por una constante
si E ≤ 8g. La desigualdad externa no se demuestra en este archivo.

Registro técnico. Codex (basado en GPT-6, versión no expuesta), esfuerzo no expuesto por la interfaz, agente cintura_lean de Prometeox. 16-12-2026. Estimaciones explícitas para el intervalo k≤18 de la sección sobre empaquetamiento.

## Main results

* `sparse_quadratic`: De E≤18g² se obtiene Rg≤48E√g para g≥1 y E≥g.
* `sparse_linear`: De E≤8g se obtiene R≤4096.
* `first_edges`: Con m≤18B se obtiene m≤(g/8)² para g≥10¹².
-/

@[expose] public section

namespace Multiplicidad.Inferior

open Real

/-- Hipótesis externa para un grafo de rango r y e aristas. -/
def Sparse (g e r : ℝ) : Prop := 2 ≤ r → r*g ≤ 4*e*log r

variable {g r e m : ℝ}

theorem log_root (hr : 0 < r) : log r ≤ 2 * √r := by
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hr)
  rw [log_sqrt hr.le] at h
  linarith

theorem log_quadratic (lg : 1 ≤ g) (hr : 0 < r) (cap : r ≤ 18*g^2) :
    log r ≤ 12 * √g := by
  have h : r ≤ (9*g)^2 := by nlinarith only [cap,sq_nonneg g]
  have sq : √(9*g) ≤ 3*√g := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith only [sq_sqrt (show 0 ≤ g by linarith)]⟩
  have logh := log_le_log hr h
  rw [log_pow] at logh
  have pos : 0 < 9*g := by linarith
  norm_num at logh
  linarith [log_root pos]

theorem sparse_quadratic (lg : 1 ≤ g) (ge : g ≤ e) (cap : e ≤ 18*g^2)
    (re : r ≤ e) (sp : Sparse g e r) : r*g ≤ 48*e*√g := by
  have hg : 0 ≤ g := by linarith
  have he : 0 ≤ e := by linarith
  by_cases big : 2 ≤ r
  · have h := log_quadratic lg (show 0 < r by linarith) (re.trans cap)
    linarith only [sp big,mul_le_mul_of_nonneg_left h he]
  · have one : 1 ≤ √g := (le_sqrt (by norm_num) hg).mpr (by simpa using lg)
    have small := mul_le_mul_of_nonneg_right (le_of_not_ge big) hg
    linarith only [small,ge,he,mul_le_mul_of_nonneg_left one he]

theorem sparse_linear (hg : 0 < g) (cap : e ≤ 8*g) (sp : Sparse g e r) : r ≤ 4096 := by
  by_cases big : 2 ≤ r
  · have hr : 0 < r := by linarith
    have h : r ≤ 64*√r := by
      apply le_of_mul_le_mul_right _ hg
      have step := mul_le_mul_of_nonneg_right cap (log_nonneg (show 1 ≤ r by linarith))
      linarith only [sp big,step,mul_le_mul_of_nonneg_left (log_root hr) hg.le]
    have rt : √r ≤ 64 := by nlinarith only [h, sq_sqrt hr.le]
    nlinarith only [rt,sqrt_nonneg r,sq_sqrt hr.le]
  · linarith

theorem large_sqrt (lg : 10^12 ≤ g) : 1000000 ≤ √g := by
  apply (le_sqrt (by norm_num) (show 0 ≤ g by linarith)).mpr
  linarith

theorem first_edges (lg : 10^12 ≤ g) (ge : g ≤ e) (cap : e ≤ 18*g^2)
    (re : r ≤ e) (sp : Sparse g e r) (omitted : m ≤ 18*r) :
    m ≤ 15552*g*√g ∧ m ≤ (g/8)^2 := by
  have hg : 0 < g := by linarith
  have h := sparse_quadratic (by linarith) ge cap re sp
  have bound : m ≤ 15552*g*√g := by
    apply le_of_mul_le_mul_right _ hg
    linarith only [h,mul_le_mul_of_nonneg_right omitted hg.le,
      mul_le_mul_of_nonneg_right cap (sqrt_nonneg g)]
  have step : 995328*√g ≤ g := by
    nlinarith only [large_sqrt lg,sq_sqrt hg.le,sqrt_nonneg g]
  exact ⟨bound,by linarith only [bound,mul_le_mul_of_nonneg_left step hg.le]⟩

end Multiplicidad.Inferior
