/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.GraphSpectrum
public import Formalizations.Physics.GHUX.Plane

/-!
# Eigenvalues, Gram bounds and double multiplicity

If TᴴT is diagonal, each eigenvector expresses the squared modulus of the eigenvalue as a
weighted mean of the entries of the diagonal. For a double slope an extreme coordinate vanishes in
its eigenplane, which forces the central entry. The argument requires similarity to the diagonal,
not only the characteristic polynomial.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Boundary
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {J T : Matrix ι ι ℂ} {d : ι → ℂ} {r : ι → ℝ}
variable {a : ℂ} {v : ι → ℂ}

theorem weighted (hg : Tᴴ*T = realDiag r) (he : T *ᵥ v = a • v) :
    (∑ i, r i * ‖v i‖^2) = ‖a‖^2 * ∑ i, ‖v i‖^2 := by
  have hh : star v ⬝ᵥ ((realDiag r) *ᵥ v) =
      star (a • v) ⬝ᵥ (a • v) := by
    rw [← hg,← he,star_mulVec,← dotProduct_mulVec,mulVec_mulVec]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Finset.mul_sum,Complex.ofReal_sum]
  calc
    _ = star v ⬝ᵥ ((realDiag r) *ᵥ v) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Complex.ofReal_mul,square_abs,realDiag,mulVec_diagonal,Pi.star_apply,
        Complex.star_def]
      ring
    _ = _ := by
      rw [hh]
      apply Finset.sum_congr rfl
      intro i _
      rw [Complex.ofReal_mul,square_abs,square_abs,Pi.star_apply,Pi.smul_apply,
        smul_eq_mul,Complex.star_def,map_mul]
      ring

theorem supported_bounds (hg : Tᴴ*T = realDiag r) (he : T *ᵥ v = a • v)
    (hv : v ≠ 0) {s t : ℝ} (hb : ∀ i, v i ≠ 0 → s ≤ r i ∧ r i ≤ t) :
    s ≤ ‖a‖^2 ∧ ‖a‖^2 ≤ t := by
  have hp : 0 < ∑ i, ‖v i‖^2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,
      sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [← weighted hg he,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hz : v i = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_right (hb i hz).1 (sq_nonneg _)
  · apply le_of_mul_le_mul_right _ hp
    rw [← weighted hg he,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hz : v i = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_right (hb i hz).2 (sq_nonneg _)

theorem eigen_column (hj : J.det ≠ 0) (he : J*T = diagonal d * J) (i : ι) :
    ∃ v, J *ᵥ v = Pi.single i 1 ∧ v ≠ 0 ∧ T *ᵥ v = d i • v := by
  have hu := J.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hj)
  obtain ⟨w,hw⟩ := mulVec_surjective_iff_isUnit.mpr hu (Pi.single i 1)
  refine ⟨w,hw,?_,?_⟩
  · intro hz
    have hh := congrFun hw i
    simp [hz] at hh
  · apply mulVec_injective_of_isUnit hu
    rw [mulVec_mulVec,he,← mulVec_mulVec,mulVec_smul,hw]
    funext j
    by_cases hz : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hz]

theorem eigen_cancel (hj : J.det ≠ 0) (he : J*T = diagonal d * J)
    {i j : ι} (hij : i ≠ j) (hd : d i = d j) (p : ι) :
    ∃ v, v ≠ 0 ∧ v p = 0 ∧ T *ᵥ v = d i • v := by
  obtain ⟨v,hv,hn,hu⟩ := eigen_column hj he i
  obtain ⟨w,hw,_,ht⟩ := eigen_column hj he j
  by_cases hz : v p = 0
  · exact ⟨v,hn,hz,hu⟩
  refine ⟨(v p) • w - (w p) • v,?_,?_,?_⟩
  · intro hm
    have hh := congrArg (fun z => (J *ᵥ z) j) hm
    simp [mulVec_sub,mulVec_smul,hv,hw,Pi.single_eq_of_ne hij.symm,hz] at hh
  · simp [mul_comm]
  · rw [mulVec_sub,mulVec_smul,mulVec_smul,hu,ht,← hd,smul_sub,
      smul_comm (v p),smul_comm (w p)]

theorem determinant_law (hj : J.det ≠ 0) (he : J*T = diagonal d * J)
    (hg : Tᴴ*T = realDiag r) : (∏ i, ‖d i‖^2) = ∏ i, r i := by
  have ht : T.det = ∏ i, d i := by
    have hh := congrArg Matrix.det he
    rw [det_mul,det_mul,det_diagonal,mul_comm _ J.det] at hh
    exact mul_left_cancel₀ hj hh
  have hh := congrArg Matrix.det hg
  rw [det_mul,det_conjTranspose,ht,realDiag,det_diagonal,Complex.star_def] at hh
  apply Complex.ofReal_injective
  rw [Finset.prod_pow,← norm_prod,square_abs,mul_comm,Complex.ofReal_prod,hh]

theorem constant_slope (hj : J.det ≠ 0) (he : J*T = diagonal d * J)
    (hg : Tᴴ*T = realDiag r) (hd : ∀ i, d i = a) (i : ι) : r i = ‖a‖^2 := by
  have hu : T = diagonal d := by
    apply (J.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hj)).isRegular.left
    change J*T = J*diagonal d
    rw [he]
    ext u v
    rw [diagonal_mul,mul_diagonal,hd,hd,mul_comm]
  rw [hu,diagonal_conjTranspose,diagonal_mul_diagonal,realDiag] at hg
  have hh := congrArg (fun M => M i i) hg.symm
  rw [diagonal_apply_eq,diagonal_apply_eq,Pi.star_apply,Complex.star_def,hd,mul_comm,
    ← square_abs] at hh
  exact Complex.ofReal_injective hh

end GHUX.Boundary
