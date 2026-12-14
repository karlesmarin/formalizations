/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.MuestrasStatement
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# H1 of T12: `G(x) = K(1/x)/x`, smoothness and link (GHU X)

`Gfun p x = ((A (1 + xA)⁻¹)_{νν}).re` with `A = 𝓜²`. It is proved:
* `response_eq`: `K p s = (1/s) · Gfun p (1/s)` for `s ≠ 0` (matrix algebra);
* `Gfun` is `C^∞` at each `x ≥ 0` (`1 + xA` is invertible because `A = 𝓜𝓜` with `𝓜` real
  Hermitian, hence `1 + xA` is positive definite; the inverse is smooth by
  `contDiffAt_ringInverse`);
* `exists_cutoff`: a function that is `C^8` at each `x ≥ 0` coincides on `[0,∞)` with a global
  `C^8` function (cutoff function `Real.smoothTransition`);
* `exists_G`: there exists `G : Parameters → ℝ → ℝ` with `ContDiff ℝ 8 (G p)` and the link, for
  every real `p` (without uniform bound: compactness of the box is not needed).

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Muestras

open GHUX.Spectral GHUX.RingMatrix Matrix
open scoped ContDiff ComplexOrder

noncomputable section

theorem eight_lt_inf : (8 : WithTop ℕ∞) < ∞ := by
  have h : ((8 : ℕ∞) : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 8)
  simpa using h

theorem eight_le_inf : (8 : WithTop ℕ∞) ≤ ∞ := eight_lt_inf.le

theorem eight_ne_inf : (8 : WithTop ℕ∞) ≠ ∞ := eight_lt_inf.ne

section Smooth
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem scalar_contDiffAt {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) (i j : n)
    {x₀ : ℝ} (h : IsUnit (1 + (x₀ : ℂ) • A)) :
    ContDiffAt ℝ ∞ (fun x : ℝ => ((B * ((1 : Matrix n n ℂ) + (x : ℂ) • A)⁻¹) i j).re) x₀ := by
  obtain ⟨u, hu⟩ := h
  have hg : ContDiff ℝ ∞ (fun x : ℝ => (1 + (x : ℂ) • A)) := by
    have : (fun x : ℝ => (1 + (x : ℂ) • A)) = fun x : ℝ => (1 : Matrix n n ℂ) + x • A := by
      funext x; simp [Complex.coe_smul]
    rw [this]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have h1 : ContDiffAt ℝ ∞ Ring.inverse (1 + (x₀ : ℂ) • A) := by
    rw [← hu]; exact contDiffAt_ringInverse ℝ u
  have h2 := h1.comp x₀ hg.contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun x : ℝ => B * Ring.inverse ((1 : Matrix n n ℂ) + (x : ℂ) • A)) x₀ :=
    contDiffAt_const.mul h2
  let ent : Matrix n n ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h4 := (Complex.reCLM.contDiff.comp (LinearMap.toContinuousLinearMap ent).contDiff).contDiffAt
    |>.comp x₀ h3
  refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp [ent, Matrix.nonsing_inv_eq_ringInverse]
  rfl

end Smooth

/-- `1 + xA` is invertible for `x ≥ 0` if `A = B B` with `B` Hermitian. -/
theorem isUnit_one_add {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (hB : B.IsHermitian) {x : ℝ} (hx : 0 ≤ x) : IsUnit (1 + (x : ℂ) • (B * B)) := by
  have h1 : (B * B).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self B
    rwa [hB.eq] at this
  have h2 : ((x : ℂ) • (B * B)).PosSemidef := h1.smul (by exact_mod_cast hx)
  exact (Matrix.PosDef.one.add_posSemidef h2).isUnit

/-- `G(x) = K(1/x)/x` in matrix form: `((A (1 + xA)⁻¹)_{νν}).re`, `A = 𝓜²`. -/
def Gfun (p : Parameters) (x : ℝ) : ℝ :=
  (((p.physical ^ 2) * ((1 : Matrix Site Site ℂ) + (x : ℂ) • p.physical ^ 2)⁻¹)
    (Sum.inl 0) (Sum.inl 0)).re

theorem coupling_real (p : Parameters) (i : Fin 7) (j : Fin 6) :
    (starRingEnd ℂ) (coupling p.m p.t p.q p.r i j) = coupling p.m p.t p.q p.r i j := by
  have h₂ : (starRingEnd ℂ) (2:ℂ) = 2 := by simpa using Complex.conj_ofReal 2
  have h₄ : (starRingEnd ℂ) (4:ℂ) = 4 := by simpa using Complex.conj_ofReal 4
  fin_cases i <;> fin_cases j <;>
    norm_num [coupling, bond, GHUX.Sparse.value, h₂, h₄, one_div]

/-- `𝓜/f` is Hermitian (a copy of `Parameters.hermitian` of `SpectralHermitian`, which is not
imported because of its memory cost). -/
theorem unit_hermitian (p : Parameters) : p.unitMatrix.IsHermitian := by
  change p.unitMatrixᴴ = p.unitMatrix
  ext i j
  rw [conjTranspose_apply, Complex.star_def]
  rcases i with i|i <;> rcases j with j|j
  · simp [Parameters.unitMatrix, model, GHUX.Propagator.mass, RingMatrix.p, diagonal_apply, eq_comm]
    split_ifs <;> simp_all
  · exact coupling_real p i j
  · exact coupling_real p j i
  · simp [Parameters.unitMatrix, model, GHUX.Propagator.mass, rsite, diagonal_apply, eq_comm]
    split_ifs <;> simp_all

theorem physical_hermitian (p : Parameters) : p.physical.IsHermitian := by
  unfold Parameters.physical
  have h := unit_hermitian p
  unfold Matrix.IsHermitian at h ⊢
  rw [Matrix.conjTranspose_smul, h]
  simp

theorem Gfun_contDiffAt (p : Parameters) {x : ℝ} (hx : 0 ≤ x) :
    ContDiffAt ℝ ∞ (Gfun p) x := by
  have hu : IsUnit (1 + (x : ℂ) • (p.physical * p.physical)) :=
    isUnit_one_add p.physical (physical_hermitian p) hx
  rw [← pow_two] at hu
  exact scalar_contDiffAt (p.physical ^ 2) (p.physical ^ 2) (Sum.inl 0) (Sum.inl 0) hu

theorem response_eq (p : Parameters) {s : ℝ} (hs0 : 0 < s) :
    response p s = (1 / s) * Gfun p (1 / s) := by
  unfold response Gfun
  have hs : s ≠ 0 := hs0.ne'
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hdet : IsUnit (1 + ((1 / s : ℝ) : ℂ) • p.physical ^ 2).det := by
    have hu : IsUnit (1 + ((1 / s : ℝ) : ℂ) • (p.physical * p.physical)) :=
      isUnit_one_add p.physical (physical_hermitian p) (by positivity)
    rw [← pow_two] at hu
    exact (Matrix.isUnit_iff_isUnit_det _).mp hu
  have e : (s : ℂ) • (1 : Matrix Site Site ℂ) + p.physical ^ 2 =
      (s : ℂ) • (1 + ((1 / s : ℝ) : ℂ) • p.physical ^ 2) := by
    rw [smul_add, smul_smul]
    push_cast
    rw [mul_one_div_cancel hs', one_smul]
  rw [e]
  have hinv : ((s : ℂ) • ((1 : Matrix Site Site ℂ) + ((1 / s : ℝ) : ℂ) • p.physical ^ 2))⁻¹ =
      ((1 / s : ℝ) : ℂ) • ((1 : Matrix Site Site ℂ) + ((1 / s : ℝ) : ℂ) • p.physical ^ 2)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv _ hdet]
    have : (s : ℂ) * ((1 / s : ℝ) : ℂ) = 1 := by push_cast; field_simp
    rw [this, one_smul]
  rw [hinv, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]

theorem exists_cutoff {g : ℝ → ℝ} (hg : ∀ x : ℝ, 0 ≤ x → ContDiffAt ℝ 8 g x) :
    ∃ G : ℝ → ℝ, ContDiff ℝ 8 G ∧ ∀ x, 0 ≤ x → G =ᶠ[nhds x] g := by
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ y, |y| < δ → ContDiffAt ℝ 8 g y := by
    have := (hg 0 le_rfl).eventually eight_ne_inf
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp this
    exact ⟨δ, hδ, fun y hy => h (by simpa [Real.dist_eq] using hy)⟩
  have good : ∀ x, -δ < x → ContDiffAt ℝ 8 g x := by
    intro x hx
    rcases le_or_gt 0 x with h | h
    · exact hg x h
    · exact hball x (by rw [abs_lt]; constructor <;> linarith)
  let χ : ℝ → ℝ := fun x => Real.smoothTransition ((x + δ / 2) / (δ / 4))
  have hχ : ContDiff ℝ 8 χ := by
    have h1 : ContDiff ℝ 8 Real.smoothTransition := Real.smoothTransition.contDiff.of_le eight_le_inf
    exact h1.comp ((contDiff_id.add contDiff_const).div_const _)
  refine ⟨fun x => χ x * g x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge (-δ) x with h | h
    · exact hχ.contDiffAt.mul (good x h)
    · have hev : (fun x => χ x * g x) =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (show x < -δ / 2 by linarith)] with y hy
        have : (y + δ / 2) / (δ / 4) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by simp at hy; linarith) (by positivity)
        simp [χ, Real.smoothTransition.zero_of_nonpos this]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro x hx
    filter_upwards [Ioi_mem_nhds (show -δ / 4 < x by linarith)] with y hy
    have : 1 ≤ (y + δ / 2) / (δ / 4) := by
      rw [le_div_iff₀ (by positivity)]
      have : -δ / 4 < y := hy
      linarith
    simp [χ, Real.smoothTransition.one_of_one_le this]

/-- **H1**: there exists a global `C^8` function `G` with `K p s = (1/s) G p (1/s)` for all `s > 0`
and all `p`. -/
theorem exists_G : ∃ G : Parameters → ℝ → ℝ, (∀ p, ContDiff ℝ 8 (G p)) ∧
    (∀ p : Parameters, ∀ x : ℝ, 0 ≤ x → G p =ᶠ[nhds x] Gfun p) ∧
    ∀ p : Parameters, ∀ s : ℝ, 0 < s → response p s = (1 / s) * G p (1 / s) := by
  have h : ∀ p : Parameters, ∃ G : ℝ → ℝ, ContDiff ℝ 8 G ∧ ∀ x, 0 ≤ x → G =ᶠ[nhds x] Gfun p :=
    fun p => exists_cutoff fun x hx => (Gfun_contDiffAt p hx).of_le eight_le_inf
  choose G hG hGe using h
  refine ⟨G, hG, hGe, fun p s hs => ?_⟩
  rw [response_eq p hs, (hGe p (1 / s) (by positivity)).self_of_nhds]

end

end GHUX.Muestras
