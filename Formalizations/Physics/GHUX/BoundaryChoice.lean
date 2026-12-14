/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.BoundarySpace
public import Mathlib.Tactic.LinearCombination

/-!
# Realization with local kernels and lepton bound

The diagonal construction realizes any choice of the admissible slopes. For the remaining local
bases, a lower bound for the norm of the second lepton projection is obtained in every positive
dimension, using a vector of the dual basis in the regular case.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Boundary
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B C : Matrix ι ι ℂ} {l : Bool} {k : ι → Fin 4}

theorem local_of_regular (ha : A.det ≠ 0) (hc : C.det ≠ 0)
    (hi : Aᴴ * A + Bᴴ * B = 1) (he : C * B = diagonal (slope l ∘ k) * (C * A)) :
    Local l k A B C := by
  refine ⟨hi,fun x y => ?_⟩
  have hh (z : ι → ℂ) : C *ᵥ (B *ᵥ z) =
      diagonal (slope l ∘ k) *ᵥ (C *ᵥ (A *ᵥ z)) := by
    simp only [mulVec_mulVec,he]
  constructor
  · rintro ⟨z,rfl,rfl⟩
    exact hh z
  · intro hm
    obtain ⟨z,hz⟩ := mulVec_surjective_iff_isUnit.mpr
      (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ha)) x
    refine ⟨z,hz,?_⟩
    apply mulVec_injective_of_isUnit (C.isUnit_iff_isUnit_det.mpr
      (isUnit_iff_ne_zero.mpr hc))
    rw [hh,hz,hm]

def normalize (a : ℂ) : ℂ := ((Real.sqrt (1 + ‖a‖^2) : ℝ):ℂ)⁻¹

theorem normalize_ne (a : ℂ) : normalize a ≠ 0 := by
  unfold normalize
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')

theorem normalized (a : ℂ) :
    star (normalize a) * normalize a + star (a*normalize a) * (a*normalize a) = 1 := by
  have hn : star (normalize a) * normalize a * (1 + star a * a) = 1 := by
    have hu : 1 + ‖a‖^2 ≠ 0 := by positivity
    rw [show star a * a = (↑(‖a‖^2) : ℂ) from
      (mul_comm _ _).trans ((Complex.mul_conj _).trans (by rw [Complex.normSq_eq_norm_sq]))]
    simp only [normalize,Complex.star_def,map_inv₀,Complex.conj_ofReal]
    rw [← mul_inv,← Complex.ofReal_mul,← sq,Real.sq_sqrt (le_of_lt (by positivity : 0 < 1 + ‖a‖^2)),
      ← Complex.ofReal_one,← Complex.ofReal_add]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hu)
  rw [star_mul]
  linear_combination hn

theorem diagonal_model (l : Bool) (k : ι → Fin 4) :
    ∃ A B : Matrix ι ι ℂ, Local l k A B 1 ∧ A.det ≠ 0 ∧ B.det ≠ 0 := by
  let d := slope l ∘ k
  let A := diagonal (normalize ∘ d)
  let B := diagonal d * A
  have ha : A.det ≠ 0 := by
    rw [show A = diagonal (normalize ∘ d) from rfl,det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => normalize_ne _
  have hc : (1 : Matrix ι ι ℂ).det ≠ 0 := by rw [det_one]; exact one_ne_zero
  have h : Local l k A B 1 := by
    apply local_of_regular ha hc
    · unfold B A
      rw [diagonal_mul_diagonal,diagonal_conjTranspose,diagonal_conjTranspose,
        diagonal_mul_diagonal,diagonal_mul_diagonal,diagonal_add,← diagonal_one]
      congr 1
      funext i
      exact normalized (d i)
    · rw [Matrix.one_mul,Matrix.one_mul]
  exact ⟨A,B,h,ha,(h.regular hc).2.1⟩

namespace Local

theorem own_line (h : Local l k A B C) (hc : C.det ≠ 0) (i : ι) :
    ∃ v z : ι → ℂ, v ≠ 0 ∧ A *ᵥ z = v ∧ B *ᵥ z = slope l (k i) • v := by
  obtain ⟨v,hv⟩ := mulVec_surjective_iff_isUnit.mpr
    (C.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hc)) (Pi.single i 1)
  have hn : v ≠ 0 := by
    intro hz
    have he := congrFun hv i
    simp [hz] at he
  refine ⟨v,?_⟩
  have he : C *ᵥ (slope l (k i) • v) = diagonal (slope l ∘ k) *ᵥ (C *ᵥ v) := by
    rw [mulVec_smul,hv]
    funext j
    by_cases hj : j=i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hj]
  obtain ⟨z,hz,hy⟩ := (h.kernel _ _).mpr he
  exact ⟨z,hn,hz,hy⟩

theorem lepton_bound [Nonempty ι] (h : Local true k A B C) : 1/9 ≤ ‖B‖^2 := by
  by_cases hc : C.det = 0
  · rw [(h.split hc).2.2.2]
    norm_num
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨v,z,hv,ha,hb⟩ := h.own_line hc i
  have hz : z ≠ 0 := fun he => hv (by rw [← ha,he,mulVec_zero])
  have hu : len (B *ᵥ z) = ‖slope true (k i)‖ * len v := by
    rw [hb,len,len,WithLp.toLp_smul,norm_smul]
  have hsq := lengths h.iso z
  rw [ha,hu,mul_pow] at hsq
  have he := le_op B z
  have ht := pow_le_pow_left₀ (show 0 ≤ len (B *ᵥ z) from norm_nonneg _) he 2
  rw [hu,mul_pow,mul_pow] at ht
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (len_pos hz))
  linarith [mul_le_mul_of_nonneg_right (lepton_floor (k i)) (sq_nonneg (len v))]

end Local
end GHUX.Boundary
