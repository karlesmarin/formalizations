/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Topology.Compactness.Compact

/-!
# Bounds by compactness (GHU X, T12, premise H2)

`lip_abstract`: if `g((γ,h),x)` is `C²` in a neighborhood of each point of `Γ × Z × I` (compact
sets, `Γ` and `Z` convex, `0 ∈ Z`), there exist `Lγ, Lg ≥ 0` with `g` `Lγ`-Lipschitz in `γ`
(uniformly in `h, x`) and `‖f'(z) - f'(0)‖ ≤ Lg ‖z‖` for `f(w) = g((γ,w),x)`, `z ∈ Z`. It is the
ingredient that `lipschitz_of_even` needs; the constants are existential.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Muestras

open Set
open scoped ContDiff

theorem lip_abstract {E1 E2 E3 : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [NormedAddCommGroup E3] [NormedSpace ℝ E3]
    {g : (E1 × E2) × E3 → ℝ} {Γ : Set E1} {Z : Set E2} {I : Set E3}
    (hΓ : IsCompact Γ) (hΓc : Convex ℝ Γ) (hZ : IsCompact Z) (hZc : Convex ℝ Z)
    (hZ0 : (0 : E2) ∈ Z) (hI : IsCompact I)
    (hg : ∀ u ∈ (Γ ×ˢ Z) ×ˢ I, ContDiffAt ℝ 2 g u) :
    ∃ Lγ Lg : ℝ, 0 ≤ Lγ ∧ 0 ≤ Lg ∧
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, ∀ h ∈ Z, ∀ x ∈ I,
        |g ((γ, h), x) - g ((γ', h), x)| ≤ Lγ * ‖γ - γ'‖) ∧
      (∀ γ ∈ Γ, ∀ x ∈ I, ∀ z ∈ Z, DifferentiableAt ℝ (fun w => g ((γ, w), x)) z) ∧
      (∀ γ ∈ Γ, ∀ x ∈ I, ∀ z ∈ Z,
        ‖fderiv ℝ (fun w => g ((γ, w), x)) z - fderiv ℝ (fun w => g ((γ, w), x)) 0‖ ≤
          Lg * ‖z‖) := by
  have hK : IsCompact ((Γ ×ˢ Z) ×ˢ I) := (hΓ.prod hZ).prod hI
  -- inclusiones
  let J1 : E1 →L[ℝ] (E1 × E2) × E3 :=
    ((ContinuousLinearMap.id ℝ E1).prod (0 : E1 →L[ℝ] E2)).prod (0 : E1 →L[ℝ] E3)
  let J2 : E2 →L[ℝ] (E1 × E2) × E3 :=
    ((0 : E2 →L[ℝ] E1).prod (ContinuousLinearMap.id ℝ E2)).prod (0 : E2 →L[ℝ] E3)
  let P : (((E1 × E2) × E3) →L[ℝ] ℝ) →L[ℝ] (E2 →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E2 ((E1 × E2) × E3) ℝ).flip J2
  let Dh : (E1 × E2) × E3 → (E2 →L[ℝ] ℝ) := fun u => P (fderiv ℝ g u)
  have hg1 : ∀ u ∈ (Γ ×ˢ Z) ×ˢ I, ContDiffAt ℝ 1 (fderiv ℝ g) u := fun u hu =>
    (hg u hu).fderiv_right (by norm_num)
  have hDh : ∀ u ∈ (Γ ×ˢ Z) ×ˢ I, ContDiffAt ℝ 1 Dh u := fun u hu =>
    P.contDiff.contDiffAt.comp u (hg1 u hu)
  have hDh0 : ∀ u ∈ (Γ ×ˢ Z) ×ˢ I, ContDiffAt ℝ 0 (fderiv ℝ Dh) u := fun u hu =>
    (hDh u hu).fderiv_right (by norm_num)
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn
    (f := fderiv ℝ g) (fun u hu => ((hg1 u hu).continuousAt).continuousWithinAt)
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn
    (f := fderiv ℝ Dh) (fun u hu => ((hDh0 u hu).continuousAt).continuousWithinAt)
  have hdiff : ∀ u ∈ (Γ ×ˢ Z) ×ˢ I, DifferentiableAt ℝ g u := fun u hu =>
    (hg u hu).differentiableAt (by norm_num)
  have hdDh : ∀ u ∈ (Γ ×ˢ Z) ×ˢ I, DifferentiableAt ℝ Dh u := fun u hu =>
    (hDh u hu).differentiableAt (by norm_num)
  refine ⟨max C1 0 * ‖J1‖, max C2 0 * ‖J2‖, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro γ hγ γ' hγ' h hh x hx
    let ι : E1 → (E1 × E2) × E3 := fun c => ((c, h), x)
    have hι : ∀ c, HasFDerivAt ι J1 c := fun c =>
      ((hasFDerivAt_id c).prodMk (hasFDerivAt_const h c)).prodMk (hasFDerivAt_const x c)
    have hmem : ∀ c ∈ Γ, ι c ∈ (Γ ×ˢ Z) ×ˢ I := fun c hc => ⟨⟨hc, hh⟩, hx⟩
    have hφ : ∀ c ∈ Γ, HasFDerivAt (fun c => g (ι c)) ((fderiv ℝ g (ι c)).comp J1) c := fun c hc =>
      (hdiff _ (hmem c hc)).hasFDerivAt.comp c (hι c)
    have key := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun c => g (ι c))
      (C := max C1 0 * ‖J1‖) (s := Γ) (fun c hc => (hφ c hc).differentiableAt)
      (fun c hc => by
        rw [(hφ c hc).fderiv]
        calc ‖(fderiv ℝ g (ι c)).comp J1‖ ≤ ‖fderiv ℝ g (ι c)‖ * ‖J1‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ max C1 0 * ‖J1‖ :=
              mul_le_mul_of_nonneg_right ((hC1 _ (hmem c hc)).trans (le_max_left _ _))
                (norm_nonneg _))
      hΓc hγ' hγ
    simpa [Real.norm_eq_abs, ι] using key
  · intro γ hγ x hx z hz
    let ι : E2 → (E1 × E2) × E3 := fun w => ((γ, w), x)
    have hι : ∀ w, HasFDerivAt ι J2 w := fun w =>
      ((hasFDerivAt_const γ w).prodMk (hasFDerivAt_id w)).prodMk (hasFDerivAt_const x w)
    exact ((hdiff _ ⟨⟨hγ, hz⟩, hx⟩).hasFDerivAt.comp z (hι z)).differentiableAt
  · intro γ hγ x hx z hz
    let ι : E2 → (E1 × E2) × E3 := fun w => ((γ, w), x)
    have hι : ∀ w, HasFDerivAt ι J2 w := fun w =>
      ((hasFDerivAt_const γ w).prodMk (hasFDerivAt_id w)).prodMk (hasFDerivAt_const x w)
    have hmem : ∀ w ∈ Z, ι w ∈ (Γ ×ˢ Z) ×ˢ I := fun w hw => ⟨⟨hγ, hw⟩, hx⟩
    have hf : ∀ w ∈ Z, fderiv ℝ (fun w => g ((γ, w), x)) w = Dh (ι w) := fun w hw =>
      ((hdiff _ (hmem w hw)).hasFDerivAt.comp w (hι w)).fderiv
    have hφ : ∀ w ∈ Z, HasFDerivAt (fun w => Dh (ι w)) ((fderiv ℝ Dh (ι w)).comp J2) w := fun w hw =>
      (hdDh _ (hmem w hw)).hasFDerivAt.comp w (hι w)
    have key := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun w => Dh (ι w))
      (C := max C2 0 * ‖J2‖) (s := Z) (fun w hw => (hφ w hw).differentiableAt)
      (fun w hw => by
        rw [(hφ w hw).fderiv]
        calc ‖(fderiv ℝ Dh (ι w)).comp J2‖ ≤ ‖fderiv ℝ Dh (ι w)‖ * ‖J2‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ max C2 0 * ‖J2‖ :=
              mul_le_mul_of_nonneg_right ((hC2 _ (hmem w hw)).trans (le_max_left _ _))
                (norm_nonneg _))
      hZc hZ0 hz
    rw [hf z hz, hf 0 hZ0]
    simpa using key

end GHUX.Muestras
