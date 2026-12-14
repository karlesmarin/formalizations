/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.FarAbsorb
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Mean value of a window of positive measure

The difference of two readings is the pointwise difference somewhere in the window. Any
probability concentrated in the interval is admitted, including Dirac masses.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Far

open Set MeasureTheory

theorem attained {l h : ℝ} (le : l ≤ h) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (supp : ∀ᵐ x ∂μ, x ∈ Icc l h) {f : ℝ → ℝ}
    (con : ContinuousOn f (Icc l h)) (hin : Integrable f μ) :
    ∃ x ∈ Icc l h, f x = ∫ y, f y ∂μ := by
  obtain ⟨a, ha, lo⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr le) con
  obtain ⟨b, hb, hi⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr le) con
  have above : f a ≤ ∫ y, f y ∂μ := by
    have order : ∀ᵐ x ∂μ, f a ≤ f x := supp.mono fun _ hx => lo hx
    simpa using integral_mono_ae (integrable_const (f a)) hin order
  have below : (∫ y, f y ∂μ) ≤ f b := by
    have order : ∀ᵐ x ∂μ, f x ≤ f b := supp.mono fun _ hx => hi hx
    simpa using integral_mono_ae hin (integrable_const (f b)) order
  rcases le_total a b with hab | hba
  · have sub := Icc_subset_Icc ha.1 hb.2
    obtain ⟨x, hx, ex⟩ := intermediate_value_Icc hab (con.mono sub)
      (show (∫ y, f y ∂μ) ∈ Icc (f a) (f b) from ⟨above,below⟩)
    exact ⟨x,sub hx,ex⟩
  · have sub := Icc_subset_Icc hb.1 ha.2
    obtain ⟨x, hx, ex⟩ := intermediate_value_Icc hba (con.neg.mono sub)
      (show -(∫ y, f y ∂μ) ∈ Icc (-f b) (-f a) from ⟨neg_le_neg below,neg_le_neg above⟩)
    exact ⟨x,sub hx,neg_injective ex⟩

theorem difference {l h : ℝ} (le : l ≤ h) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (supp : ∀ᵐ x ∂μ, x ∈ Icc l h) {f g : ℝ → ℝ}
    (fc : ContinuousOn f (Icc l h)) (gc : ContinuousOn g (Icc l h))
    (fi : Integrable f μ) (gi : Integrable g μ) :
    ∃ x ∈ Icc l h, f x - g x = (∫ y, f y ∂μ) - ∫ y, g y ∂μ := by
  rw [← integral_sub fi gi]
  exact attained le supp (fc.sub gc) (fi.sub gi)

end GHUX.Far
