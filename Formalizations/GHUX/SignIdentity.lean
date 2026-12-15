/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# GHU X: the sign identity of the response

Let `M` be a Hermitian matrix, `x > 0`, `A(x) = (x I + M† M)⁻¹ M†`, `Γ` a Hermitian matrix and `v`
an eigenvector of `Γ` with real eigenvalue `ε`. With `w = (M + i √x I)⁻¹ v`,
`ε v† A(x) v = w† (M Γ + Γ M) w / 2`. For `M = [[P, D], [D†, R]]` with `P`, `R` Hermitian and
`Γ = diag(1, -1)` this equals `w_L† P w_L - w_R† R w_R`; for `R = 0` and `P` positive semidefinite
the form `v† A(x) v` is therefore nonnegative on the first side. The inertia count of the response
and the zero structure of the minors are not formalized.

## Main results

* `GHUX.SignIdentity.sign_identity`: `ε v† A(x) v = w† (M Γ + Γ M) w / 2` for a Hermitian `M`, a Hermitian `Γ` with `Γ v = ε v`, and `w = (M + i √x I)⁻¹ v`
* `GHUX.SignIdentity.sign_blocks`: in block form the right-hand side is `w_L† P w_L - w_R† R w_R`
* `GHUX.SignIdentity.sign_nonneg`: with `R = 0` and `P` positive semidefinite, `v† A(x) v ≥ 0` for `v` supported on the first side

## References

* C. Marín, *Neutrino Masses and Majorana Phases in a Five-Site Inverse Seesaw*, Zenodo (2026), doi:10.5281/zenodo.25189922, `co:puertos` and the sign identity preceding it.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace GHUX.SignIdentity

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- For any `K`, `a† (K b) = (K† a)† b`. -/
theorem star_dot_mulVec (K : Matrix n n ℂ) (a b : n → ℂ) :
    star a ⬝ᵥ (K *ᵥ b) = star (Kᴴ *ᵥ a) ⬝ᵥ b := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.conjTranspose_conjTranspose]

theorem shift_kernel {M : Matrix n n ℂ} (hM : Mᴴ = M) {c : ℂ} (hc : c.re = 0) (hc0 : c ≠ 0)
    (u : n → ℂ) (hu : (M + c • (1 : Matrix n n ℂ)) *ᵥ u = 0) : u = 0 := by
  have h1 : star u ⬝ᵥ ((M + c • (1 : Matrix n n ℂ)) *ᵥ u) = 0 := by rw [hu]; simp
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] at h1
  have hherm : M.IsHermitian := hM
  have him : (star u ⬝ᵥ (M *ᵥ u)).im = 0 := hherm.im_star_dotProduct_mulVec_self u
  have hq : 0 ≤ star u ⬝ᵥ u := dotProduct_star_self_nonneg u
  have hqim : (star u ⬝ᵥ u).im = 0 := (Complex.nonneg_iff.mp hq).2.symm
  have h2 := congrArg Complex.im h1
  rw [Complex.add_im, him, Complex.mul_im, hc, hqim] at h2
  have hcim : c.im ≠ 0 := by
    intro h
    exact hc0 (Complex.ext hc h)
  have hqre : (star u ⬝ᵥ u).re = 0 := by
    have : c.im * (star u ⬝ᵥ u).re = 0 := by simpa using h2
    exact (mul_eq_zero.mp this).resolve_left hcim
  have hq0 : star u ⬝ᵥ u = 0 := Complex.ext hqre hqim
  exact dotProduct_star_self_eq_zero.mp hq0

theorem isUnit_shift {M : Matrix n n ℂ} (hM : Mᴴ = M) {c : ℂ} (hc : c.re = 0) (hc0 : c ≠ 0) :
    IsUnit (M + c • (1 : Matrix n n ℂ)) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro a b hab
  have : (M + c • (1 : Matrix n n ℂ)) *ᵥ (a - b) = 0 := by
    rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hab
  exact sub_eq_zero.mp (shift_kernel hM hc hc0 _ this)


/-- The imaginary shift `c = i √x`. -/
noncomputable def shiftC (x : ℝ) : ℂ := Complex.I * (Real.sqrt x : ℂ)

/-- The amplitude `A(x) = (x I + M† M)⁻¹ M†`. -/
noncomputable def amp (M : Matrix n n ℂ) (x : ℝ) : Matrix n n ℂ :=
  ((x : ℂ) • (1 : Matrix n n ℂ) + Mᴴ * M)⁻¹ * Mᴴ

theorem shiftC_re (x : ℝ) : (shiftC x).re = 0 := by simp [shiftC]

theorem shiftC_ne {x : ℝ} (hx : 0 < x) : shiftC x ≠ 0 := by
  have : (Real.sqrt x : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hx).ne'
  simp [shiftC, this]

theorem shiftC_star (x : ℝ) : star (shiftC x) = -shiftC x := by
  apply Complex.ext <;> simp [shiftC]

theorem shiftC_sq {x : ℝ} (hx : 0 < x) : (-shiftC x) * shiftC x = (x : ℂ) := by
  have h : (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hx.le
  calc (-shiftC x) * shiftC x = (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) *
        (-(Complex.I * Complex.I)) := by simp only [shiftC]; ring
    _ = (x : ℂ) := by rw [h, Complex.I_mul_I]; ring

theorem factor (M : Matrix n n ℂ) (c : ℂ) (x : ℝ) (h : (-c) * c = (x : ℂ)) :
    (x : ℂ) • (1 : Matrix n n ℂ) + M * M = (M + (-c) • (1 : Matrix n n ℂ)) * (M + c • 1) := by
  rw [add_mul, mul_add, mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [← h]
  module


theorem sign_identity (M Γ : Matrix n n ℂ) (hM : Mᴴ = M) (hΓ : Γᴴ = Γ) {x : ℝ} (hx : 0 < x)
    (v : n → ℂ) (ε : ℝ) (hv : Γ *ᵥ v = (ε : ℂ) • v) :
    (ε : ℂ) * (star v ⬝ᵥ (amp M x *ᵥ v)) =
      (star ((M + shiftC x • (1 : Matrix n n ℂ))⁻¹ *ᵥ v) ⬝ᵥ
        ((M * Γ + Γ * M) *ᵥ ((M + shiftC x • (1 : Matrix n n ℂ))⁻¹ *ᵥ v))) / 2 := by
  set c := shiftC x with hcdef
  set N : Matrix n n ℂ := M + c • 1 with hN
  set N' : Matrix n n ℂ := M + (-c) • 1 with hN'
  have hNu : IsUnit N := isUnit_shift hM (shiftC_re x) (shiftC_ne hx)
  have hN'u : IsUnit N' :=
    isUnit_shift (c := -c) hM (by simp [hcdef, shiftC_re]) (neg_ne_zero.mpr (shiftC_ne hx))
  have hNdet : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hNu
  set w : n → ℂ := N⁻¹ *ᵥ v with hw
  have hNw : N *ᵥ w = v := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hNdet, Matrix.one_mulVec]
  have hf1 : (x : ℂ) • (1 : Matrix n n ℂ) + Mᴴ * M = N' * N := by
    rw [hM]; exact factor M c x (shiftC_sq hx)
  have hf2 : (x : ℂ) • (1 : Matrix n n ℂ) + Mᴴ * M = N * N' := by
    rw [hM]
    have := factor M (-c) x (by rw [neg_neg, mul_comm]; exact shiftC_sq hx)
    rwa [neg_neg] at this
  have hBu : IsUnit ((x : ℂ) • (1 : Matrix n n ℂ) + Mᴴ * M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (by rw [hf1]; exact hN'u.mul hNu)
  set u : n → ℂ := amp M x *ᵥ v with hu
  have hBuu : (N * N') *ᵥ u = M *ᵥ v := by
    rw [← hf2, hu, amp, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hBu, Matrix.one_mul, hM]
  have hcomm : M * N = N * M := by
    simp [hN, mul_add, add_mul]
  have h1 : N *ᵥ (N' *ᵥ u) = N *ᵥ (M *ᵥ w) := by
    calc N *ᵥ (N' *ᵥ u) = (N * N') *ᵥ u := Matrix.mulVec_mulVec u N N'
      _ = M *ᵥ v := hBuu
      _ = M *ᵥ (N *ᵥ w) := by rw [hNw]
      _ = (M * N) *ᵥ w := Matrix.mulVec_mulVec w M N
      _ = (N * M) *ᵥ w := by rw [hcomm]
      _ = N *ᵥ (M *ᵥ w) := (Matrix.mulVec_mulVec w N M).symm
  have h2 : N' *ᵥ u = M *ᵥ w := (Matrix.mulVec_injective_iff_isUnit.mpr hNu) h1
  have hNH : Nᴴ = N' := by
    rw [hN, hN', Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hM,
      hcdef, shiftC_star]
  have h3 : star v ⬝ᵥ u = star w ⬝ᵥ (M *ᵥ w) := by
    have := star_dot_mulVec Nᴴ w u
    rw [Matrix.conjTranspose_conjTranspose, hNH, h2, hNw] at this
    exact this.symm
  rw [h3]
  have hstarc : star c = -c := by rw [hcdef]; exact shiftC_star x
  have hMw : M *ᵥ w = v - c • w := by
    have h := hNw
    rw [hN, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    exact eq_sub_of_add_eq h
  have hN'w : star w ⬝ᵥ (N' *ᵥ w) = star v ⬝ᵥ w := by
    have h := star_dot_mulVec Nᴴ w w
    rw [Matrix.conjTranspose_conjTranspose, hNH, hNw] at h
    exact h
  have e1 : star v ⬝ᵥ w =
      star w ⬝ᵥ (M *ᵥ w) + (-c) * (star w ⬝ᵥ w) := by
    rw [← hN'w, hN', Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  have e2 : star w ⬝ᵥ v = star w ⬝ᵥ (M *ᵥ w) + c * (star w ⬝ᵥ w) := by
    conv_lhs => rw [← hNw]
    rw [hN, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  have s1 : (M * Γ + Γ * M) *ᵥ w = M *ᵥ (Γ *ᵥ w) + Γ *ᵥ (M *ᵥ w) := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec w M Γ, ← Matrix.mulVec_mulVec w Γ M]
  have t1 : star w ⬝ᵥ (M *ᵥ (Γ *ᵥ w)) =
      star v ⬝ᵥ (Γ *ᵥ w) + c * (star w ⬝ᵥ (Γ *ᵥ w)) := by
    have h := star_dot_mulVec M w (Γ *ᵥ w)
    rw [hM, hMw] at h
    rw [h, star_sub, star_smul, hstarc, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  have t2 : star w ⬝ᵥ (Γ *ᵥ (M *ᵥ w)) =
      star w ⬝ᵥ (Γ *ᵥ v) - c * (star w ⬝ᵥ (Γ *ᵥ w)) := by
    rw [hMw, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have t3 : star v ⬝ᵥ (Γ *ᵥ w) = (ε : ℂ) * (star v ⬝ᵥ w) := by
    have h := star_dot_mulVec Γ v w
    rw [hΓ, hv, star_smul] at h
    rw [h, smul_dotProduct, smul_eq_mul]
    simp
  have t4 : star w ⬝ᵥ (Γ *ᵥ v) = (ε : ℂ) * (star w ⬝ᵥ v) := by
    rw [hv, dotProduct_smul, smul_eq_mul]
  rw [s1, dotProduct_add, t1, t2, t3, t4, e1, e2]
  ring


section Blocks

variable {ιL ιR : Type*} [Fintype ιL] [Fintype ιR] [DecidableEq ιL] [DecidableEq ιR]

theorem block_anticomm (P : Matrix ιL ιL ℂ) (R : Matrix ιR ιR ℂ) (D : Matrix ιL ιR ℂ) :
    (Matrix.fromBlocks P D Dᴴ R * Matrix.fromBlocks (1 : Matrix ιL ιL ℂ) 0 0 (-1 : Matrix ιR ιR ℂ) +
      Matrix.fromBlocks (1 : Matrix ιL ιL ℂ) 0 0 (-1 : Matrix ιR ιR ℂ) * Matrix.fromBlocks P D Dᴴ R) =
    Matrix.fromBlocks (P + P) 0 0 (-R + -R) := by
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]

/-- The sign identity in block form: for `M = [[P, D], [D†, R]]` with `P`, `R` Hermitian, and
`v` an eigenvector of `Γ = diag(1, -1)` with eigenvalue `ε`, `ε v† A(x) v = w_L† P w_L - w_R† R w_R`
where `w = (M + i √x)⁻¹ v`. -/
theorem sign_blocks (P : Matrix ιL ιL ℂ) (R : Matrix ιR ιR ℂ) (D : Matrix ιL ιR ℂ)
    (hP : Pᴴ = P) (hR : Rᴴ = R) {x : ℝ} (hx : 0 < x) (v : ιL ⊕ ιR → ℂ) (ε : ℝ)
    (hv : (Matrix.fromBlocks (1 : Matrix ιL ιL ℂ) 0 0 (-1 : Matrix ιR ιR ℂ)) *ᵥ v = (ε : ℂ) • v) :
    (ε : ℂ) * (star v ⬝ᵥ (amp (Matrix.fromBlocks P D Dᴴ R) x *ᵥ v)) =
      star ((((Matrix.fromBlocks P D Dᴴ R) + shiftC x • (1 : Matrix (ιL ⊕ ιR) (ιL ⊕ ιR) ℂ))⁻¹ *ᵥ v)
          ∘ Sum.inl) ⬝ᵥ
        (P *ᵥ ((((Matrix.fromBlocks P D Dᴴ R) + shiftC x • (1 : Matrix (ιL ⊕ ιR) (ιL ⊕ ιR) ℂ))⁻¹
          *ᵥ v) ∘ Sum.inl)) -
      star ((((Matrix.fromBlocks P D Dᴴ R) + shiftC x • (1 : Matrix (ιL ⊕ ιR) (ιL ⊕ ιR) ℂ))⁻¹ *ᵥ v)
          ∘ Sum.inr) ⬝ᵥ
        (R *ᵥ ((((Matrix.fromBlocks P D Dᴴ R) + shiftC x • (1 : Matrix (ιL ⊕ ιR) (ιL ⊕ ιR) ℂ))⁻¹
          *ᵥ v) ∘ Sum.inr)) := by
  have hM : (Matrix.fromBlocks P D Dᴴ R)ᴴ = Matrix.fromBlocks P D Dᴴ R := by
    rw [Matrix.fromBlocks_conjTranspose, hP, hR, Matrix.conjTranspose_conjTranspose]
  have hΓ : (Matrix.fromBlocks (1 : Matrix ιL ιL ℂ) 0 0 (-1 : Matrix ιR ιR ℂ))ᴴ =
      Matrix.fromBlocks (1 : Matrix ιL ιL ℂ) 0 0 (-1 : Matrix ιR ιR ℂ) := by
    rw [Matrix.fromBlocks_conjTranspose]
    simp
  rw [sign_identity _ _ hM hΓ hx v ε hv, block_anticomm]
  set w := (((Matrix.fromBlocks P D Dᴴ R) + shiftC x • (1 : Matrix (ιL ⊕ ιR) (ιL ⊕ ιR) ℂ))⁻¹ *ᵥ v)
  have hw : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := (Sum.elim_comp_inl_inr w).symm
  rw [hw, Matrix.fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, Matrix.mulVec, Finset.mul_sum]
  simp only [add_mul, mul_add, neg_mul, mul_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  ring

/-- With `R = 0` and `P` positive semidefinite, no quadratic form of the response on the first
side changes sign. -/
theorem sign_nonneg (P : Matrix ιL ιL ℂ) (hP : Matrix.PosSemidef P) (D : Matrix ιL ιR ℂ) {x : ℝ}
    (hx : 0 < x) (v : ιL ⊕ ιR → ℂ)
    (hv : (Matrix.fromBlocks (1 : Matrix ιL ιL ℂ) 0 0 (-1 : Matrix ιR ιR ℂ)) *ᵥ v = v) :
    0 ≤ star v ⬝ᵥ (amp (Matrix.fromBlocks P D Dᴴ (0 : Matrix ιR ιR ℂ)) x *ᵥ v) := by
  have h := sign_blocks P (0 : Matrix ιR ιR ℂ) D hP.1 (by simp) hx v 1
    (by simpa using hv)
  rw [Complex.ofReal_one, one_mul, Matrix.zero_mulVec, dotProduct_zero, sub_zero] at h
  rw [h]
  exact hP.dotProduct_mulVec_nonneg _

end Blocks

end GHUX.SignIdentity
