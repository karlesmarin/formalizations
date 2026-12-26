/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.QuantumMechanics.SpeedLimit.FreeOrbitFloor
public import Formalizations.Physics.QuantumMechanics.SpeedLimit.QuditEntangling
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The time floor in the laboratory frame, with an unbounded free part

`φ` solves `φ' = -i (H₀(t) + B(t)) φ` and `w` solves `w' = -i H₀(t) w`, with the same initial unit
vector. `H₀(t)` is symmetric on a fixed domain, the same for all `t`, and may be unbounded; `B(t)`
is symmetric, linear and within `D` of a real multiple of the identity. Then the Fubini–Study angle
between `w` and `φ` is at most `D T`. Neither a propagator nor the interaction picture is used. That
both solutions exist, stay in the domain and are differentiable at every real time is assumed, so
controls with jumps are not covered.

## Main results

* `QSL.LabFrame.arccos_sqrt_le`: if `f` takes values in `[0, 1]`, starts at `1` and moves at rate at most `2 D √(f (1 - f))`, then `arccos √(f T) ≤ D T` for `T ≥ 0`
* `QSL.LabFrame.re_conj_mul_le`: for `z = ⟪w, φ⟫`, the real part of `z̄ (-i ⟪w, B φ⟫)` is at most `D |z| √(1 - |z|²)` in absolute value
* `QSL.LabFrame.fsAngle_le`: free and full evolution separate at rate at most `D`
* `QSL.LabFrame.arccos_sub_le_time`: floor from the overlap of the target with the freely evolved state

## References

* The comparison with the free solution replaces the interaction picture; no external result is used.
-/

@[expose] public section

noncomputable section

open QSL.Qudit QSL.FreeOrbit Filter Topology Complex

namespace QSL.LabFrame

lemma arccos_two_mul_sq_sub_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.arccos (2 * x ^ 2 - 1) = 2 * Real.arccos x := by
  have h2 : Real.arccos x ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 h0
  have h3 := Real.arccos_nonneg x
  rw [← Real.arccos_cos (x := 2 * Real.arccos x) (by linarith) (by linarith), Real.cos_two_mul,
    Real.cos_arccos (by linarith) h1]

/-- If `f` takes values in `[0, 1]`, starts at `1` and moves at rate at most `2 D √(f (1 - f))`, then
`arccos √(f T) ≤ D T`, so `f T ≥ cos² (D T)` while `D T ≤ π / 2`. The extremes `0` and `1`, where the
angle is not differentiable, are allowed. -/
theorem arccos_sqrt_le {f f' : ℝ → ℝ} {D T : ℝ} (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hf : ∀ t, HasDerivAt f (f' t) t) (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ 1)
    (hb : ∀ t, |f' t| ≤ 2 * D * Real.sqrt (f t * (1 - f t))) (hi : f 0 = 1) :
    Real.arccos (Real.sqrt (f T)) ≤ D * T := by
  have key : ∀ k ∈ Set.Ioo (0 : ℝ) 1,
      Real.arccos (k * (2 * f T - 1)) ≤ 2 * D * T + Real.arccos k := by
    intro k hk
    have hlt : ∀ t, (k * (2 * f t - 1)) ^ 2 < 1 := by
      intro t
      have h2 : (2 * f t - 1) ^ 2 ≤ 1 := by nlinarith [h0 t, h1 t]
      have h3 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
      rw [mul_pow]
      nlinarith [sq_nonneg k, sq_nonneg (2 * f t - 1)]
    have hd : ∀ t, HasDerivAt (fun s => Real.arccos (k * (2 * f s - 1)))
        (-(1 / Real.sqrt (1 - (k * (2 * f t - 1)) ^ 2)) * (k * (2 * f' t))) t := by
      intro t
      have h2 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (hlt t))
      exact (Real.hasDerivAt_arccos (by linarith [h2.1]) (by linarith [h2.2])).comp t
        ((((hf t).const_mul 2).sub_const 1).const_mul k)
    have hB : ∀ t, ‖-(1 / Real.sqrt (1 - (k * (2 * f t - 1)) ^ 2)) * (k * (2 * f' t))‖ ≤ 2 * D := by
      intro t
      have hp : 0 < Real.sqrt (1 - (k * (2 * f t - 1)) ^ 2) := Real.sqrt_pos.2 (by linarith [hlt t])
      have hs : 2 * k * Real.sqrt (f t * (1 - f t)) ≤ Real.sqrt (1 - (k * (2 * f t - 1)) ^ 2) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (h0 t) (by linarith [h1 t]))]
        nlinarith [hk.1, hk.2]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hp),
        abs_of_pos hk.1, abs_two, one_div, inv_mul_le_iff₀ hp]
      calc k * (2 * |f' t|) ≤ k * (2 * (2 * D * Real.sqrt (f t * (1 - f t)))) := by
            have := hb t
            have := hk.1.le
            gcongr
        _ = 2 * D * (2 * k * Real.sqrt (f t * (1 - f t))) := by ring
        _ ≤ 2 * D * Real.sqrt (1 - (k * (2 * f t - 1)) ^ 2) := by gcongr
        _ = _ := by ring
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (C := 2 * D)
      (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => hB x) convex_univ (Set.mem_univ 0)
      (Set.mem_univ T)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hT, hi] at this
    have h2 := (abs_le.1 this).2
    norm_num at h2
    linarith
  have h2 : Real.arccos (1 * (2 * f T - 1)) ≤ 2 * D * T + Real.arccos 1 := by
    refine le_of_tendsto_of_tendsto (b := 𝓝[<] (1 : ℝ))
      (f := fun k => Real.arccos (k * (2 * f T - 1))) (g := fun k => 2 * D * T + Real.arccos k)
      ?_ ?_ ?_
    · exact ((Real.continuous_arccos.comp (continuous_id.mul continuous_const)).tendsto 1).mono_left
        nhdsWithin_le_nhds
    · exact ((continuous_const.add Real.continuous_arccos).tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with k hk using key k hk
  rw [one_mul, Real.arccos_one, add_zero] at h2
  have h3 := arccos_two_mul_sq_sub_one (Real.sqrt_nonneg (f T)) (Real.sqrt_le_one.2 (h1 T))
  rw [Real.sq_sqrt (h0 T)] at h3
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- For `z = ⟪w, φ⟫`, the real part of `z̄ (-i ⟪w, B φ⟫)` is at most `D |z| √(1 - |z|²)` in absolute
value: the part of `φ` along `w` turns the phase only. -/
theorem re_conj_mul_le {B : E →ₗ[ℂ] E} (hB : ∀ u v, inner ℂ (B u) v = inner ℂ u (B v))
    {m D : ℝ} (hD : ∀ v, ‖B v - (m : ℂ) • v‖ ≤ D * ‖v‖) {w φ : E} (hw : ‖w‖ = 1) (hφ : ‖φ‖ = 1) :
    |(star (inner ℂ w φ) * -(I * inner ℂ w (B φ))).re| ≤
      D * Real.sqrt (‖inner ℂ w φ‖ ^ 2 * (1 - ‖inner ℂ w φ‖ ^ 2)) := by
  set z := inner ℂ w φ with hz
  set r := φ - z • w with hr
  have hww : inner ℂ w w = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hw]; simp
  have hwr : inner ℂ w r = 0 := by
    rw [hr, inner_sub_right, inner_smul_right, hww, ← hz]; ring
  have hnr : ‖r‖ ^ 2 = 1 - ‖z‖ ^ 2 := by
    have h1 : ‖φ‖ ^ 2 = ‖z • w‖ ^ 2 + ‖r‖ ^ 2 := by
      have h2 : inner ℂ (z • w) r = 0 := by rw [inner_smul_left, hwr, mul_zero]
      have h3 := @norm_add_sq ℂ E _ _ _ (z • w) r
      rw [h2, hr, add_sub_cancel] at h3
      simpa using h3
    rw [hφ, norm_smul, hw] at h1
    linarith
  have ha : (inner ℂ w (B w)).im = 0 := by
    have h1 : (starRingEnd ℂ) (inner ℂ w (B w)) = inner ℂ w (B w) := by
      rw [inner_conj_symm, hB]
    exact Complex.conj_eq_iff_im.1 h1
  have hq : inner ℂ w (B φ) = z * inner ℂ w (B w) + inner ℂ w (B r - (m : ℂ) • r) := by
    have : φ = z • w + r := by rw [hr]; abel
    rw [inner_sub_right, inner_smul_right, hwr, mul_zero, sub_zero]
    conv_lhs => rw [this, map_add, map_smul, inner_add_right, inner_smul_right]
  have hb : ‖inner ℂ w (B r - (m : ℂ) • r)‖ ≤ D * ‖r‖ :=
    (norm_inner_le_norm _ _).trans (by rw [hw, one_mul]; exact hD r)
  have hre : (star z * -(I * inner ℂ w (B φ))).re
      = (star z * -(I * inner ℂ w (B r - (m : ℂ) • r))).re := by
    rw [hq]
    simp only [Complex.star_def, mul_re, mul_im, neg_re, neg_im, add_re, add_im, conj_re, conj_im,
      I_re, I_im, ha]
    ring
  rw [hre]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_star, norm_neg, norm_mul, norm_I, one_mul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), ← hnr, Real.sqrt_sq (norm_nonneg _)]
  calc ‖z‖ * ‖inner ℂ w (B r - (m : ℂ) • r)‖ ≤ ‖z‖ * (D * ‖r‖) := by gcongr
    _ = D * (‖z‖ * ‖r‖) := by ring

/-- `φ` solves the Schrödinger equation with generator `H t` on the domain `S`. -/
structure Solves (S : Submodule ℂ E) (H : ℝ → S →ₗ[ℂ] E) (φ : ℝ → S) : Prop where
  symm : ∀ t (u v : S), inner ℂ (H t u) (v : E) = inner ℂ (u : E) (H t v)
  deriv : ∀ t, HasDerivAt (fun s => (φ s : E)) (-(I • H t (φ t))) t

variable {S : Submodule ℂ E}

theorem Solves.norm_eq {H : ℝ → S →ₗ[ℂ] E} {φ : ℝ → S} (h : Solves S H φ) (t : ℝ) :
    ‖(φ t : E)‖ = ‖(φ 0 : E)‖ := by
  have hd : ∀ s, HasDerivAt (fun r => inner ℂ (φ r : E) (φ r : E)) 0 s := by
    intro s
    convert (h.deriv s).inner ℂ (h.deriv s) using 1
    rw [inner_neg_right, inner_neg_left, inner_smul_right, inner_smul_left, h.symm]
    simp
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have h3 : ((‖(φ t : E)‖ : ℂ)) ^ 2 = ((‖(φ 0 : E)‖ : ℂ)) ^ 2 := by
    simpa [inner_self_eq_norm_sq_to_K] using hc
  have h4 : ‖(φ t : E)‖ ^ 2 = ‖(φ 0 : E)‖ ^ 2 := by exact_mod_cast h3
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h4

/-- **Free and full evolution separate at rate at most `D`.** -/
theorem fsAngle_le {H₀ H : ℝ → S →ₗ[ℂ] E} {B : ℝ → E →ₗ[ℂ] E}
    (hH : ∀ t (v : S), H t v = H₀ t v + B t v)
    (hB : ∀ t u v, inner ℂ (B t u) v = inner ℂ u (B t v))
    {m : ℝ → ℝ} {D T : ℝ} (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hBD : ∀ t v, ‖B t v - (m t : ℂ) • v‖ ≤ D * ‖v‖)
    {w φ : ℝ → S} (hw : Solves S H₀ w) (hφ : Solves S H φ) (h0 : w 0 = φ 0)
    (h1 : ‖(φ 0 : E)‖ = 1) : fsAngle (w T : E) (φ T : E) ≤ D * T := by
  have nw : ∀ t, ‖(w t : E)‖ = 1 := fun t => by rw [hw.norm_eq, h0, h1]
  have nφ : ∀ t, ‖(φ t : E)‖ = 1 := fun t => by rw [hφ.norm_eq, h1]
  have hz : ∀ t, HasDerivAt (fun s => inner ℂ (w s : E) (φ s : E))
      (-(I * inner ℂ (w t : E) (B t (φ t)))) t := by
    intro t
    convert (hw.deriv t).inner ℂ (hφ.deriv t) using 1
    rw [hH, smul_add, inner_neg_right, inner_neg_left, inner_add_right, inner_smul_right,
      inner_smul_right, inner_smul_left, hw.symm, Complex.conj_I]
    ring
  have hf : ∀ t, HasDerivAt (fun s => ‖inner ℂ (w s : E) (φ s : E)‖ ^ 2)
      (2 * (star (inner ℂ (w t : E) (φ t : E)) * -(I * inner ℂ (w t : E) (B t (φ t)))).re) t := by
    intro t
    convert (hz t).norm_sq using 1
    rw [Complex.inner, Complex.star_def, mul_comm (-(I * _))]
  have hle : ∀ t, ‖inner ℂ (w t : E) (φ t : E)‖ ≤ 1 := fun t =>
    (norm_inner_le_norm _ _).trans (by rw [nw, nφ, one_mul])
  have := arccos_sqrt_le hD hT hf (fun t => sq_nonneg _)
    (fun t => pow_le_one₀ (norm_nonneg _) (hle t))
    (fun t => by
      rw [abs_mul, abs_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (re_conj_mul_le (hB t) (hBD t) (nw t) (nφ t)) two_pos.le)
    (by rw [h0, inner_self_eq_norm_sq_to_K, h1]; simp)
  rwa [Real.sqrt_sq (norm_nonneg _)] at this

/-- **Floor from the overlap of the target with the freely evolved state.** -/
theorem arccos_sub_le_time {H₀ H : ℝ → S →ₗ[ℂ] E} {B : ℝ → E →ₗ[ℂ] E}
    (hH : ∀ t (v : S), H t v = H₀ t v + B t v)
    (hB : ∀ t u v, inner ℂ (B t u) v = inner ℂ u (B t v))
    {m : ℝ → ℝ} {D T : ℝ} (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hBD : ∀ t v, ‖B t v - (m t : ℂ) • v‖ ≤ D * ‖v‖)
    {w φ : ℝ → S} (hw : Solves S H₀ w) (hφ : Solves S H φ) (h0 : w 0 = φ 0)
    (h1 : ‖(φ 0 : E)‖ = 1) {t : E} (ht : ‖t‖ = 1) {c e : ℝ} (hc : ‖inner ℂ t (w T : E)‖ ≤ c)
    (he : 1 - e ≤ ‖inner ℂ t (φ T : E)‖) :
    Real.arccos c - Real.arccos (1 - e) ≤ D * T := by
  have h2 := fsAngle_le hH hB hD hT hBD hw hφ h0 h1
  have h3 := fsAngle_le_fsAngle_add_fsAngle ht (show ‖(φ T : E)‖ = 1 by rw [hφ.norm_eq, h1])
    (show ‖(w T : E)‖ = 1 by rw [hw.norm_eq, h0, h1])
  have h4 : fsAngle t (φ T : E) ≤ Real.arccos (1 - e) := Real.arccos_le_arccos he
  have h5 : fsAngle (φ T : E) (w T : E) = fsAngle (w T : E) (φ T : E) := by
    rw [fsAngle, norm_inner_symm, fsAngle]
  have h6 : Real.arccos c ≤ fsAngle t (w T : E) := Real.arccos_le_arccos hc
  linarith

end QSL.LabFrame
