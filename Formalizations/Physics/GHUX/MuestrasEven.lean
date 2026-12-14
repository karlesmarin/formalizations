/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# H2 of T12, abstract part: even functions are Lipschitz in `hh^T`

* `geom`: for `h = (a,b)`, `h' = (a',b')` with coordinates `≥ 0`,
  `max(‖h‖,‖h'‖) ‖h - h'‖ ≤ √2 ‖hh^T - h'h'^T‖_F` (Euclidean norms).
* `even_lipschitz`: if `f : ℝ × ℝ → ℝ` is even and differentiable with `‖f'(z)‖ ≤ Lg ‖z‖` (a
  consequence of `f'` being `Lg`-Lipschitz and `f'(0) = 0`, `even_fderiv_zero`), then for `h, h'`
  in the quadrant `|f h - f h'| ≤ Lg · max(‖h‖,‖h'‖) · ‖h - h'‖`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Muestras

/-- Polynomial bound: `u (u + v - 2 w) ≤ 2 (u² + v² - 2 w²)` if `v ≤ u`, `w ≥ 0`, `w² ≤ u v`. -/
theorem key_ineq {u v w : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hw : 0 ≤ w) (hwuv : w ^ 2 ≤ u * v) :
    u * (u + v - 2 * w) ≤ 2 * (u ^ 2 + v ^ 2 - 2 * w ^ 2) := by
  nlinarith [sq_nonneg (u - v), sq_nonneg (u - 2 * w), sq_nonneg (w - v), mul_nonneg hv hw,
    mul_nonneg hw (sub_nonneg.mpr hvu), mul_nonneg hv (sub_nonneg.mpr hvu)]

/-- Geometry of `hh^T` in the quadrant: `max(‖h‖²,‖h'‖²) ‖h-h'‖² ≤ 2 ‖hh^T - h'h'^T‖_F²`
(Euclidean and Frobenius norm in coordinates). -/
theorem geom {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b') :
    max (a ^ 2 + b ^ 2) (a' ^ 2 + b' ^ 2) * ((a - a') ^ 2 + (b - b') ^ 2) ≤
      2 * ((a ^ 2 - a' ^ 2) ^ 2 + 2 * (a * b - a' * b') ^ 2 + (b ^ 2 - b' ^ 2) ^ 2) := by
  have e1 : (a - a') ^ 2 + (b - b') ^ 2 =
      (a ^ 2 + b ^ 2) + (a' ^ 2 + b' ^ 2) - 2 * (a * a' + b * b') := by ring
  have e2 : (a ^ 2 - a' ^ 2) ^ 2 + 2 * (a * b - a' * b') ^ 2 + (b ^ 2 - b' ^ 2) ^ 2 =
      (a ^ 2 + b ^ 2) ^ 2 + (a' ^ 2 + b' ^ 2) ^ 2 - 2 * (a * a' + b * b') ^ 2 := by ring
  have hw : 0 ≤ a * a' + b * b' := by positivity
  have hcs : (a * a' + b * b') ^ 2 ≤ (a ^ 2 + b ^ 2) * (a' ^ 2 + b' ^ 2) := by
    nlinarith [sq_nonneg (a * b' - a' * b)]
  rw [e1, e2]
  rcases le_total (a' ^ 2 + b' ^ 2) (a ^ 2 + b ^ 2) with h | h
  · rw [max_eq_left h]
    exact key_ineq (by positivity) h hw hcs
  · rw [max_eq_right h]
    have := key_ineq (u := a' ^ 2 + b' ^ 2) (v := a ^ 2 + b ^ 2) (w := a * a' + b * b')
      (by positivity) h hw (by linarith [hcs, mul_comm (a ^ 2 + b ^ 2) (a' ^ 2 + b' ^ 2)])
    linarith

open Set in
/-- An even function with zero derivative at `0` has `‖f'(z)‖ ≤ Lg ‖z‖` if `f'` is `Lg`-Lipschitz
at `0`; here the evenness part: `fderiv f 0 = 0`. -/
theorem even_fderiv_zero {f : ℝ × ℝ → ℝ} (hev : ∀ z, f (-z) = f z)
    (hd : DifferentiableAt ℝ f 0) : fderiv ℝ f 0 = 0 := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => f (-z)) ((fderiv ℝ f 0).comp (-(ContinuousLinearMap.id ℝ (ℝ × ℝ)))) 0 := by
    have hg : HasFDerivAt f (fderiv ℝ f 0) (-(0 : ℝ × ℝ)) := by simpa using hd.hasFDerivAt
    exact hg.comp (0 : ℝ × ℝ) (hasFDerivAt_id (0 : ℝ × ℝ)).neg
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => f (-z)) (fderiv ℝ f 0) 0 := by
    have : (fun z : ℝ × ℝ => f (-z)) = f := funext hev
    rw [this]; exact hd.hasFDerivAt
  have h3 := h1.unique h2
  refine ContinuousLinearMap.ext fun v => ?_
  have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) h3
  simp at this
  rw [zero_apply]
  linarith

open Set in
/-- Lipschitz bound of an even function on the quadrant `Q = {a,b ≥ 0}`: if `f` is differentiable
on `Q` and `‖f'(z) - f'(0)‖ ≤ Lg ‖z‖` on `Q`, then
`|f h - f h'| ≤ Lg · max(‖h‖,‖h'‖) · ‖h - h'‖` (sup norm of `ℝ × ℝ`). -/
theorem even_lipschitz {f : ℝ × ℝ → ℝ} {Lg : ℝ} (hLg : 0 ≤ Lg) (hev : ∀ z, f (-z) = f z)
    (hd : ∀ z : ℝ × ℝ, 0 ≤ z.1 → 0 ≤ z.2 → DifferentiableAt ℝ f z)
    (hL : ∀ z : ℝ × ℝ, 0 ≤ z.1 → 0 ≤ z.2 → ‖fderiv ℝ f z - fderiv ℝ f 0‖ ≤ Lg * ‖z‖)
    {h h' : ℝ × ℝ} (h1 : 0 ≤ h.1) (h2 : 0 ≤ h.2) (h1' : 0 ≤ h'.1) (h2' : 0 ≤ h'.2) :
    |f h - f h'| ≤ Lg * max ‖h‖ ‖h'‖ * ‖h - h'‖ := by
  have h0 := even_fderiv_zero hev (hd 0 le_rfl le_rfl)
  set R := max ‖h‖ ‖h'‖ with hR
  let S : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2} ∩ Metric.closedBall 0 R
  have hS : Convex ℝ S := by
    refine Convex.inter ?_ (convex_closedBall _ _)
    intro x hx y hy a b ha hb hab
    exact ⟨by simp; nlinarith [hx.1, hy.1], by simp; nlinarith [hx.2, hy.2]⟩
  have hmem : ∀ z, z ∈ ({h, h'} : Set (ℝ × ℝ)) → z ∈ S := by
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨⟨h1, h2⟩, by simp [hR]⟩
    · exact ⟨⟨h1', h2'⟩, by simp [hR]⟩
  have hb : ∀ z ∈ S, ‖fderiv ℝ f z‖ ≤ Lg * R := by
    intro z hz
    have := hL z hz.1.1 hz.1.2
    rw [h0, sub_zero] at this
    have hzR : ‖z‖ ≤ R := by simpa using hz.2
    exact this.trans (mul_le_mul_of_nonneg_left hzR hLg)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := f) (s := S)
    (fun z hz => hd z hz.1.1 hz.1.2) hb hS (hmem h' (by simp)) (hmem h (by simp))
  simpa [Real.norm_eq_abs, mul_assoc] using this

open Set in
/-- Variant of `even_lipschitz` with a convex set `Q ∋ 0` instead of the quadrant (the bounds on
`f'` are only required on `Q`). -/
theorem even_lipschitz_conv {f : ℝ × ℝ → ℝ} {Lg : ℝ} {Q : Set (ℝ × ℝ)} (hQc : Convex ℝ Q)
    (hQ0 : (0 : ℝ × ℝ) ∈ Q) (hLg : 0 ≤ Lg) (hev : ∀ z, f (-z) = f z)
    (hd : ∀ z ∈ Q, DifferentiableAt ℝ f z)
    (hL : ∀ z ∈ Q, ‖fderiv ℝ f z - fderiv ℝ f 0‖ ≤ Lg * ‖z‖)
    {h h' : ℝ × ℝ} (hh : h ∈ Q) (hh' : h' ∈ Q) :
    |f h - f h'| ≤ Lg * max ‖h‖ ‖h'‖ * ‖h - h'‖ := by
  have h0 := even_fderiv_zero hev (hd 0 hQ0)
  set R := max ‖h‖ ‖h'‖ with hR
  let S : Set (ℝ × ℝ) := Q ∩ Metric.closedBall 0 R
  have hS : Convex ℝ S := hQc.inter (convex_closedBall _ _)
  have hmem : ∀ z, z ∈ ({h, h'} : Set (ℝ × ℝ)) → z ∈ S := by
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨hh, by simp [hR]⟩
    · exact ⟨hh', by simp [hR]⟩
  have hb : ∀ z ∈ S, ‖fderiv ℝ f z‖ ≤ Lg * R := by
    intro z hz
    have := hL z hz.1
    rw [h0, sub_zero] at this
    have hzR : ‖z‖ ≤ R := by simpa using hz.2
    exact this.trans (mul_le_mul_of_nonneg_left hzR hLg)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := f) (s := S)
    (fun z hz => hd z hz.1) hb hS (hmem h' (by simp)) (hmem h (by simp))
  simpa [Real.norm_eq_abs, mul_assoc] using this

end GHUX.Muestras
