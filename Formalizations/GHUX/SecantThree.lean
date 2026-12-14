/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# GHU X: three intensities separate the torus

On the torus of pairs (u, v) of unit complex numbers, the three intensities |3+z|^2, |3i+z|^2 and
|u+i uv|^2 with z = u + uv/2 determine (u, v). The lower bound of four intensities for the channels
ee and e-mu is not formalized.

## Main results

* `ghux_secantes_three`: the three-intensity map is injective on the torus

## References

* C. Marín, *Neutrino Masses and Majorana Phases in a Five-Site Inverse Seesaw*, Zenodo (2026), doi:10.5281/zenodo.25189922, `pr:minimo-secantes`.
-/

@[expose] public section

noncomputable def meas3 (u v : ℂ) : ℝ × ℝ × ℝ :=
  (Complex.normSq (3 + (u + u * v / 2)),
   Complex.normSq (3 * Complex.I + (u + u * v / 2)),
   Complex.normSq (u + Complex.I * (u * v)))

lemma ghux_aux_unit_sum (a : ℂ) (ha : Complex.normSq a = 1) :
    -2 < a.re + a.im := by
  rw [Complex.normSq_apply] at ha
  nlinarith only [ha, sq_nonneg (a.re + 1), sq_nonneg (a.im + 1)]

lemma ghux_aux_z_sum (u v : ℂ)
    (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1) :
    -3 < (u + u * v / 2).re + (u + u * v / 2).im := by
  have hw : Complex.normSq (u * v) = 1 := by
    simp [Complex.normSq_mul, hu, hv]
  have hu' := ghux_aux_unit_sum u hu
  have hw' := ghux_aux_unit_sum (u * v) hw
  simp only [Complex.add_re, Complex.add_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im]
  linarith

lemma ghux_aux_two_measurements (z z' : ℂ)
    (hz : -3 < z.re + z.im) (hz' : -3 < z'.re + z'.im)
    (h₁ : Complex.normSq (3 + z) = Complex.normSq (3 + z'))
    (h₂ : Complex.normSq (3 * Complex.I + z) =
      Complex.normSq (3 * Complex.I + z')) :
    z = z' := by
  norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im] at h₁ h₂
  have hd : z.re - z'.re = z.im - z'.im := by
    nlinarith only [h₁, h₂]
  have hf : (z.re - z'.re) *
      (6 + z.re + z'.re + z.im + z'.im) = 0 := by
    linear_combination h₁ + (z.im + z'.im) * hd
  have hc : 0 < 6 + z.re + z'.re + z.im + z'.im := by
    linarith
  have hr : z.re - z'.re = 0 :=
    (mul_eq_zero.mp hf).resolve_right (ne_of_gt hc)
  apply Complex.ext <;> linarith

lemma ghux_aux_z_normSq (u v : ℂ)
    (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1) :
    Complex.normSq (u + u * v / 2) = 5 / 4 + v.re := by
  have hf : u + u * v / 2 = u * (1 + v / 2) := by ring
  rw [hf, Complex.normSq_mul, hu, one_mul]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im] at hv ⊢
  nlinarith only [hv]

lemma ghux_aux_third_normSq (u v : ℂ)
    (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1) :
    Complex.normSq (u + Complex.I * (u * v)) = 2 - 2 * v.im := by
  have hf : u + Complex.I * (u * v) = u * (1 + Complex.I * v) := by ring
  rw [hf, Complex.normSq_mul, hu, one_mul]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im] at hv ⊢
  nlinarith only [hv]

theorem ghux_secantes_three (u v u' v' : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hu' : ‖u'‖ = 1) (hv' : ‖v'‖ = 1)
    (h : meas3 u v = meas3 u' v') : u = u' ∧ v = v' := by
  have hu₂ : Complex.normSq u = 1 := by
    simp [Complex.normSq_eq_norm_sq, hu]
  have hv₂ : Complex.normSq v = 1 := by
    simp [Complex.normSq_eq_norm_sq, hv]
  have hu₂' : Complex.normSq u' = 1 := by
    simp [Complex.normSq_eq_norm_sq, hu']
  have hv₂' : Complex.normSq v' = 1 := by
    simp [Complex.normSq_eq_norm_sq, hv']
  have h₁ := congrArg (fun a : ℝ × ℝ × ℝ => a.1) h
  have h₂ := congrArg (fun a : ℝ × ℝ × ℝ => a.2.1) h
  have h₃ := congrArg (fun a : ℝ × ℝ × ℝ => a.2.2) h
  change Complex.normSq (3 + (u + u * v / 2)) =
    Complex.normSq (3 + (u' + u' * v' / 2)) at h₁
  change Complex.normSq (3 * Complex.I + (u + u * v / 2)) =
    Complex.normSq (3 * Complex.I + (u' + u' * v' / 2)) at h₂
  change Complex.normSq (u + Complex.I * (u * v)) =
    Complex.normSq (u' + Complex.I * (u' * v')) at h₃
  have hz : u + u * v / 2 = u' + u' * v' / 2 :=
    ghux_aux_two_measurements _ _
      (ghux_aux_z_sum u v hu₂ hv₂) (ghux_aux_z_sum u' v' hu₂' hv₂') h₁ h₂
  have hn := congrArg Complex.normSq hz
  rw [ghux_aux_z_normSq u v hu₂ hv₂,
    ghux_aux_z_normSq u' v' hu₂' hv₂'] at hn
  rw [ghux_aux_third_normSq u v hu₂ hv₂,
    ghux_aux_third_normSq u' v' hu₂' hv₂'] at h₃
  have hvv : v = v' := by
    apply Complex.ext <;> linarith only [hn, h₃]
  have hc : (1 + v / 2 : ℂ) ≠ 0 := by
    intro hc
    have hre := congrArg Complex.re hc
    norm_num [Complex.div_ofNat_re] at hre
    have hr : v.re = -2 := by linarith
    have hvs := hv₂
    rw [Complex.normSq_apply, hr] at hvs
    nlinarith only [hvs, sq_nonneg v.im]
  have hz' : u + u * v / 2 = u' + u' * v / 2 := by
    simpa only [hvv] using hz
  have hp : (u - u') * (1 + v / 2) = 0 := by
    calc
      (u - u') * (1 + v / 2) =
          (u + u * v / 2) - (u' + u' * v / 2) := by ring
      _ = 0 := sub_eq_zero.mpr hz'
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hc), hvv⟩
