/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.MuestrasSmooth
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Explicit derivatives of `Gfun` and their joint regularity (GHU X, T12, premise H2)

* `iteratedDeriv_Gfun_eq`: `∂ₓʲ Gfun p x = (-1)^j j! ((A^{j+1} (1+xA)^{-(j+1)})_{νν}).re` if
  `1 + xA` is invertible (`A = 𝓜²`).
* `Ek_contDiffAt`: `Ek j` is `C^∞` in a neighborhood of each `(γ,h,x)` with `x ≥ 0`.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Muestras

open GHUX.Spectral GHUX.RingMatrix Matrix
open scoped ContDiff

noncomputable section

section Mat
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem contDiff_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : Type*} [Fintype n]
    [DecidableEq n] (F : E → Matrix n n ℂ) (h : ∀ i j, ContDiff ℝ ∞ (fun v => F v i j)) :
    ContDiff ℝ ∞ F := by
  let L : (n → n → ℂ) →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := fun f => f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg : ContDiff ℝ ∞ (fun v i j => F v i j) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => h i j
  exact (LinearMap.toContinuousLinearMap L).contDiff.comp hg

/-- `M ↦ (M i j).re` as a continuous linear map. -/
def entRe {n : Type*} [Fintype n] [DecidableEq n] (i j : n) : Matrix n n ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (LinearMap.toContinuousLinearMap
    ({ toFun := fun M => M i j
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Matrix n n ℂ →ₗ[ℝ] ℂ))

theorem entRe_apply {n : Type*} [Fintype n] [DecidableEq n] (i j : n) (M : Matrix n n ℂ) :
    entRe i j M = (M i j).re := rfl

/-- Matrix `A = 𝓜²` of `(γ, h)`. -/
def Amat (v : PV) : Matrix Site Site ℂ := (pOf v.1 v.2).physical ^ 2

theorem Amat_smooth : ContDiff ℝ ∞ Amat := by
  have : ContDiff ℝ ∞ (fun v : PV => (pOf v.1 v.2).physical) :=
    contDiff_matrix _ (fun i j => entry_smooth i j)
  exact this.pow 2

theorem commute_inverse (A : Matrix Site Site ℂ) {x : ℝ}
    (hx : IsUnit ((1 : Matrix Site Site ℂ) + (x : ℂ) • A)) :
    A * Ring.inverse ((1 : Matrix Site Site ℂ) + (x : ℂ) • A) =
      Ring.inverse ((1 : Matrix Site Site ℂ) + (x : ℂ) • A) * A := by
  obtain ⟨u, hu⟩ := hx
  rw [← hu, Ring.inverse_unit]
  have hc : Commute A (u : Matrix Site Site ℂ) := by
    rw [hu]
    exact (Commute.one_right A).add_right ((Commute.refl A).smul_right _)
  exact (hc.units_inv_right).eq

theorem hasDerivAt_inv (A : Matrix Site Site ℂ) {x : ℝ}
    (hx : IsUnit ((1 : Matrix Site Site ℂ) + (x : ℂ) • A)) :
    HasDerivAt (fun y : ℝ => Ring.inverse ((1 : Matrix Site Site ℂ) + (y : ℂ) • A))
      (-(Ring.inverse ((1 : Matrix Site Site ℂ) + (x : ℂ) • A) * A *
        Ring.inverse ((1 : Matrix Site Site ℂ) + (x : ℂ) • A))) x := by
  obtain ⟨u, hu⟩ := hx
  have hg : HasDerivAt (fun y : ℝ => (1 : Matrix Site Site ℂ) + (y : ℂ) • A) A x := by
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h2 := h1.smul_const A
    have h3 := h2.const_add (1 : Matrix Site Site ℂ)
    exact h3.congr_deriv (one_smul ℂ A)
  have hf := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hf
  have h4 := hf.comp_hasDerivAt x hg
  have hinv : Ring.inverse ((1 : Matrix Site Site ℂ) + (x : ℂ) • A) = ((u⁻¹ : (Matrix Site Site ℂ)ˣ) : Matrix Site Site ℂ) := by
    rw [← hu, Ring.inverse_unit]
  rw [hinv]
  refine h4.congr_deriv ?_
  simp [ContinuousLinearMap.mulLeftRight_apply, mul_assoc]

theorem alg_identity (A R : Matrix Site Site ℂ) (k m : ℕ) (hc : A * R = R * A) :
    -(((m + 1 : ℕ) : ℝ) • (A ^ (k + 1) * R ^ (m + 1 + 1))) =
      -((m : ℝ) • (A ^ (k + 1) * R ^ (m + 1))) * R + A ^ k * R ^ m * -(R * A * R) := by
  have hcomm : Commute A R := hc
  have e1 : R ^ m * A = A * R ^ m := (hcomm.symm.pow_left m).eq
  have e2 : R * A = A * R := hc.symm
  have key : A ^ k * R ^ m * (R * A * R) = A ^ (k + 1) * R ^ (m + 1 + 1) := by
    calc A ^ k * R ^ m * (R * A * R) = A ^ k * (R ^ m * (R * A) * R) := by simp [mul_assoc]
      _ = A ^ k * (R ^ m * (A * R) * R) := by rw [e2]
      _ = A ^ k * ((R ^ m * A) * R * R) := by simp [mul_assoc]
      _ = A ^ k * ((A * R ^ m) * R * R) := by rw [e1]
      _ = A ^ (k + 1) * R ^ (m + 1 + 1) := by simp [pow_succ, mul_assoc]
  have key2 : A ^ (k + 1) * R ^ (m + 1) * R = A ^ (k + 1) * R ^ (m + 1 + 1) := by
    simp [pow_succ, mul_assoc]
  rw [mul_neg, key, neg_mul, smul_mul_assoc, key2]
  push_cast
  rw [add_smul, one_smul]
  abel

theorem hasDerivAt_pow_inv (A : Matrix Site Site ℂ) {x : ℝ}
    (hx : IsUnit ((1 : Matrix Site Site ℂ) + (x : ℂ) • A)) (k m : ℕ) :
    HasDerivAt (fun y : ℝ => A ^ k * Ring.inverse ((1 : Matrix Site Site ℂ) + (y : ℂ) • A) ^ m)
      (-((m : ℝ) • (A ^ (k + 1) *
        Ring.inverse ((1 : Matrix Site Site ℂ) + (x : ℂ) • A) ^ (m + 1)))) x := by
  have hc : A * Ring.inverse ((1 : Matrix Site Site ℂ) + (x : ℂ) • A) =
      Ring.inverse ((1 : Matrix Site Site ℂ) + (x : ℂ) • A) * A := commute_inverse A hx
  induction m with
  | zero =>
    have hf : (fun y : ℝ => A ^ k * Ring.inverse ((1 : Matrix Site Site ℂ) + (y : ℂ) • A) ^ 0) =
        fun _ => A ^ k := by funext y; simp
    rw [hf]
    refine (hasDerivAt_const x (A ^ k)).congr_deriv ?_
    simp
  | succ m ih =>
    have hd := ih.mul (hasDerivAt_inv A hx)
    have hf : (fun y : ℝ => A ^ k * Ring.inverse ((1 : Matrix Site Site ℂ) + (y : ℂ) • A) ^ (m + 1)) =
        ((fun y : ℝ => A ^ k * Ring.inverse ((1 : Matrix Site Site ℂ) + (y : ℂ) • A) ^ m) *
          fun y : ℝ => Ring.inverse ((1 : Matrix Site Site ℂ) + (y : ℂ) • A)) := by
      funext y; simp [pow_succ, mul_assoc]
    rw [hf]
    refine hd.congr_deriv ?_
    exact (alg_identity A _ k m hc).symm

theorem isOpen_unit (A : Matrix Site Site ℂ) :
    IsOpen {x : ℝ | IsUnit ((1 : Matrix Site Site ℂ) + (x : ℂ) • A)} := by
  have hc : Continuous fun x : ℝ => ((1 : Matrix Site Site ℂ) + (x : ℂ) • A).det := by
    have : Continuous fun x : ℝ => (1 : Matrix Site Site ℂ) + (x : ℂ) • A :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    exact this.matrix_det
  have : {x : ℝ | IsUnit ((1 : Matrix Site Site ℂ) + (x : ℂ) • A)} =
      {x : ℝ | ((1 : Matrix Site Site ℂ) + (x : ℂ) • A).det ≠ 0} := by
    ext x
    simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [this]
  exact isOpen_ne_fun hc continuous_const

/-- Explicit derivative of order `j`, for any entry. -/
def Fj (A : Matrix Site Site ℂ) (a b : Site) (j : ℕ) (x : ℝ) : ℝ :=
  (-1) ^ j * (j.factorial : ℝ) *
    ((A ^ (j + 1) * Ring.inverse ((1 : Matrix Site Site ℂ) + (x : ℂ) • A) ^ (j + 1)) a b).re

theorem iteratedDeriv_formula (A : Matrix Site Site ℂ) (a b : Site) (j : ℕ) {x : ℝ}
    (hx : IsUnit ((1 : Matrix Site Site ℂ) + (x : ℂ) • A)) :
    iteratedDeriv j (fun y : ℝ =>
      ((A * Ring.inverse ((1 : Matrix Site Site ℂ) + (y : ℂ) • A)) a b).re) x = Fj A a b j x := by
  induction j generalizing x with
  | zero => simp [Fj]
  | succ j ih =>
    have hev : (iteratedDeriv j (fun y : ℝ =>
        ((A * Ring.inverse ((1 : Matrix Site Site ℂ) + (y : ℂ) • A)) a b).re)) =ᶠ[nhds x]
        Fj A a b j := by
      filter_upwards [(isOpen_unit A).mem_nhds hx] with y hy
      exact ih hy
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hd := (entRe a b).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_pow_inv A hx (j + 1) (j + 1))
    have hd2 := hd.const_mul (((-1 : ℝ)) ^ j * (j.factorial : ℝ))
    have : Fj A a b j = fun y : ℝ => ((-1 : ℝ) ^ j * (j.factorial : ℝ)) *
        (entRe a b) (A ^ (j + 1) * Ring.inverse ((1 : Matrix Site Site ℂ) + (y : ℂ) • A) ^ (j + 1)) := by
      funext y; simp [Fj, entRe_apply]
    rw [this]
    refine (hd2.deriv).trans ?_
    have hh : ∀ (r : ℝ) (X : Matrix Site Site ℂ), (entRe a b) (-(r • X)) = -(r * (X a b).re) := by
      intro r X
      simp [entRe_apply]
    refine Eq.trans (congrArg (fun t : ℝ => (-1 : ℝ) ^ j * (j.factorial : ℝ) * t)
      (hh ((j + 1 : ℕ) : ℝ) _)) ?_
    rw [Fj, Nat.factorial_succ]
    push_cast
    ring

/-- `∂ₓʲ` of the active entry. -/
def Ek (j : ℕ) (u : PV × ℝ) : ℝ :=
  (-1) ^ j * (j.factorial : ℝ) *
    ((Amat u.1 ^ (j + 1) *
      Ring.inverse ((1 : Matrix Site Site ℂ) + (u.2 : ℂ) • Amat u.1) ^ (j + 1)) (Sum.inl 0) (Sum.inl 0)).re

theorem unit_Amat (v : PV) {x : ℝ} (hx : 0 ≤ x) :
    IsUnit ((1 : Matrix Site Site ℂ) + (x : ℂ) • Amat v) := by
  have := isUnit_one_add (pOf v.1 v.2).physical (physical_hermitian _) hx
  rwa [← pow_two] at this

theorem Gfun_eq_ring (p : Parameters) : Gfun p = fun y : ℝ =>
    (((p.physical ^ 2) * Ring.inverse ((1 : Matrix Site Site ℂ) + (y : ℂ) • p.physical ^ 2))
      (Sum.inl 0) (Sum.inl 0)).re := by
  funext y
  simp [Gfun, Matrix.nonsing_inv_eq_ringInverse]

theorem iteratedDeriv_Gfun_eq_Ek (v : PV) (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    iteratedDeriv j (Gfun (pOf v.1 v.2)) x = Ek j (v, x) := by
  rw [Gfun_eq_ring]
  exact iteratedDeriv_formula (Amat v) (Sum.inl 0) (Sum.inl 0) j (unit_Amat v hx)

theorem Ek_contDiffAt (j : ℕ) (u : PV × ℝ) (hx : 0 ≤ u.2) : ContDiffAt ℝ ∞ (Ek j) u := by
  have hu := unit_Amat u.1 hx
  obtain ⟨w, hw⟩ := hu
  have hg : ContDiff ℝ ∞ (fun u : PV × ℝ => (1 : Matrix Site Site ℂ) + (u.2 : ℂ) • Amat u.1) := by
    have : (fun u : PV × ℝ => (1 : Matrix Site Site ℂ) + (u.2 : ℂ) • Amat u.1) =
        fun u : PV × ℝ => (1 : Matrix Site Site ℂ) + u.2 • Amat u.1 := by
      funext u; simp [Complex.coe_smul]
    rw [this]
    exact contDiff_const.add (contDiff_snd.smul (Amat_smooth.comp contDiff_fst))
  have h1 : ContDiffAt ℝ ∞ Ring.inverse ((1 : Matrix Site Site ℂ) + (u.2 : ℂ) • Amat u.1) := by
    rw [← hw]; exact contDiffAt_ringInverse ℝ w
  have h2 := h1.comp u hg.contDiffAt
  have h3 := ((Amat_smooth.comp contDiff_fst).pow (j + 1)).contDiffAt.mul (h2.pow (j + 1))
  have h4 := (entRe (Sum.inl 0) (Sum.inl 0)).contDiff.contDiffAt.comp u h3
  exact (contDiffAt_const.mul h4).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u' => rfl)

end Mat

end

end GHUX.Muestras
