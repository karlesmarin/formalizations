/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Radiative
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Improper integral of the active block

Proves the absolute convergence and the equality with the spectral sum of the loop for a finite
real spectrum with vanishing first moment. Zero masses are admitted. The prefactor is taken from
the electroweak model.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section

namespace GHUX.Radiative

open MeasureTheory Set Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] (p : Spectrum ι) {y h z v : ℝ}

/-- The real positive ray is sent onto the open unit interval. -/
private theorem image_compact (hy : 0 < y) :
    (fun s : ℝ => y / (s + y)) '' Ioi 0 = Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨s, hs, rfl⟩
    change 0 < s at hs
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (lt_add_of_pos_left _ hs)⟩
  · rintro ⟨hu, hu'⟩
    have hu1 : 0 < 1 - u := sub_pos.mpr hu'
    have hpos : 0 < y * (1 - u) / u := by positivity
    refine ⟨y * (1 - u) / u, hpos, (div_eq_iff (by positivity)).mpr ?_⟩
    field_simp
    ring

private theorem jacobian (hy : 0 < y) (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
    HasDerivWithinAt (fun x : ℝ => y / (x + y)) (-(y / (s + y) ^ 2)) (Ioi 0) s := by
  change 0 < s at hs
  have hd : s + y ≠ 0 := by positivity
  have h := (hasDerivAt_const s y).fun_div ((hasDerivAt_id' s).add_const y) hd
  simpa only [zero_mul, mul_one, zero_sub, neg_div] using h.hasDerivWithinAt (s := Ioi 0)

/-- A single boson of squared mass y. The signed moment cancels before the
change of variables, so neither the Jacobian nor its proof divides by a mass. -/
theorem boson_improper (hy : 0 < y) :
    IntegrableOn (fun s => s * (y / (s + y)) * odd p s) (Ioi (0 : ℝ)) ∧
    term p y = -(∫ s in Ioi (0 : ℝ), s * (y / (s + y)) * odd p s) := by
  have hinj : InjOn (fun s : ℝ => y / (s + y)) (Ioi 0) := by
    apply StrictAntiOn.injOn
    intro s hs t _ hst
    exact div_lt_div_of_pos_left hy (add_pos hs hy) (add_lt_add_left hst _)
  have heq : EqOn (fun s => |-(y / (s + y) ^ 2)| • density p y (y / (s + y)))
      (fun s => -(s * (y / (s + y)) * odd p s)) (Ioi (0 : ℝ)) := by
    intro s hs
    change 0 < s at hs
    have hu : 0 < y / (s + y) := by positivity
    have hus : y / (s + y) * s = y * (1 - y / (s + y)) := by field_simp; ring
    dsimp only
    rw [density_eq p hs.le hu hus, smul_eq_mul, abs_neg, abs_of_pos (by positivity)]
    field_simp
  have hi : IntegrableOn (density p y) (Ioo (0 : ℝ) 1) :=
    (density_cont p hy).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← image_compact hy, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (jacobian hy) hinj] at hi
  refine ⟨integrableOn_fun_neg_iff.mp (hi.congr_fun heq measurableSet_Ioi), ?_⟩
  rw [← integral_density p hy, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← image_compact hy,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (jacobian hy) hinj,
    setIntegral_congr_fun measurableSet_Ioi heq, integral_neg]

/-- Integrand s L(s) Bν(s) from the physical momentum variable. -/
def loopIntegrand (h z s : ℝ) : ℝ :=
  s * (h ^ 2 / (s + h ^ 2) + 3 * z ^ 2 / (s + z ^ 2)) * odd p s

/-- Full two-boson identity. Integrability is part of the conclusion and
the final limit is the ordinary improper integral with the upper cut sent to infinity. -/
theorem loop_improper (hh : 0 < h) (hz : 0 < z) (hv : 0 < v) :
    IntegrableOn (loopIntegrand p h z) (Ioi (0 : ℝ)) ∧
    16 * Real.pi ^ 2 * v ^ 2 * correction p h z v =
      -(∫ s in Ioi (0 : ℝ), loopIntegrand p h z s) ∧
    Tendsto (fun R : ℝ => ∫ s in (0 : ℝ)..R, loopIntegrand p h z s)
      atTop (𝓝 (-(16 * Real.pi ^ 2 * v ^ 2 * correction p h z v))) := by
  obtain ⟨ih, eh⟩ := boson_improper p (pow_pos hh 2)
  obtain ⟨iz, ez⟩ := boson_improper p (pow_pos hz 2)
  have f : loopIntegrand p h z = (fun s =>
      s * (h ^ 2 / (s + h ^ 2)) * odd p s + 3 * (s * (z ^ 2 / (s + z ^ 2)) * odd p s)) := by
    funext s
    unfold loopIntegrand
    ring
  have hi : IntegrableOn (loopIntegrand p h z) (Ioi (0 : ℝ)) := by
    rw [f]
    exact Integrable.add ih (Integrable.const_mul iz 3)
  have he : 16 * Real.pi ^ 2 * v ^ 2 * correction p h z v =
      -(∫ s in Ioi (0 : ℝ), loopIntegrand p h z s) := by
    have hc : 16 * Real.pi ^ 2 * v ^ 2 ≠ 0 := by positivity
    rw [correction, mul_div_cancel₀ _ hc, eh, ez, f,
      integral_add ih (Integrable.const_mul iz 3), integral_const_mul]
    ring
  refine ⟨hi, he, ?_⟩
  rw [he, neg_neg]
  exact intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id

/-- Test spectrum with positive weight at zero and a mass equal to both boson masses. -/
def zeroExample : Spectrum (Fin 3) where
  mass := ![0, 1, -2]
  weight := ![1 / 2, 1 / 3, 1 / 6]
  balance := by norm_num [Fin.sum_univ_succ]

/-- At h=z=1 the zero mode contributes zero, the mass 1 tests the removable
singularity of the logarithmic factor and the mass -2 contributes a multiple of log 2. -/
theorem zero_mode_check :
    (∫ s in Ioi (0 : ℝ), loopIntegrand zeroExample 1 1 s) = 32 * Real.log 2 / 9 - 4 / 3 := by
  have he := (loop_improper zeroExample one_pos one_pos one_pos).2.1
  have ht : term zeroExample 1 = 1 / 3 - 8 * Real.log 2 / 9 := by
    norm_num [term, zeroExample, Fin.sum_univ_succ, form]
    ring
  rw [correction, one_pow, ht, mul_div_cancel₀ _ (by positivity)] at he
  linarith only [he]

end GHUX.Radiative
