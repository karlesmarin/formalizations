/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Slopes

/-!
# Local kernels and normalized projections

The columns of (A,B) form an orthonormal basis of the light doublets, and their image is the
kernel of the local rows (-diag(τ)C,C), with C arbitrary. The proof deduces the singular case,
the norm of the projections and the determinant identity without choosing a numerical basis of
its own.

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

def len (v : ι → ℂ) := ‖WithLp.toLp 2 v‖

omit [DecidableEq ι] in
theorem len_zero : len (0 : ι → ℂ) = 0 := by
  change ‖(0 : EuclideanSpace ℂ ι)‖ = 0
  exact norm_zero

omit [DecidableEq ι] in
theorem len_pos {v : ι → ℂ} (hv : v ≠ 0) : 0 < len v := by
  apply norm_pos_iff.mpr
  intro he
  exact hv (congrArg WithLp.ofLp he)

omit [DecidableEq ι] in
theorem len_dot (v : ι → ℂ) : ((len v^2 : ℝ):ℂ) = star v ⬝ᵥ v := by
  rw [len,EuclideanSpace.norm_sq_eq,Complex.ofReal_sum,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm]
  rfl

theorem lengths (h : Aᴴ * A + Bᴴ * B = 1) (v : ι → ℂ) :
    len (A *ᵥ v)^2 + len (B *ᵥ v)^2 = len v^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,len_dot,len_dot,len_dot,star_mulVec,star_mulVec,
    ← dotProduct_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,
    ← dotProduct_add,← add_mulVec,h,one_mulVec]

theorem contraction (h : Aᴴ * A + Bᴴ * B = 1) : ‖A‖ ≤ 1 := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  change len (A *ᵥ v.ofLp) ≤ len v.ofLp
  apply le_of_sq_le_sq _ (show 0 ≤ len v.ofLp from norm_nonneg _)
  linarith [lengths h v.ofLp,sq_nonneg (len (B *ᵥ v.ofLp))]

theorem le_op (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    len (A *ᵥ v) ≤ ‖A‖ * len v := A.l2_opNorm_mulVec (WithLp.toLp 2 v)

theorem extreme (h : Aᴴ * A + Bᴴ * B = 1) (hb : B.det = 0) :
    ‖A‖ = 1 := by
  obtain ⟨v,hv,he⟩ := exists_mulVec_eq_zero_iff.mpr hb
  have hh := lengths h v
  rw [he,len_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at hh
  have hs : len (A *ᵥ v) = len v :=
    (sq_eq_sq₀ (norm_nonneg _) (len_pos hv).le).mp hh
  have hu := le_op A v
  rw [hs] at hu
  exact (contraction h).antisymm (le_of_mul_le_mul_right (by rwa [one_mul]) (len_pos hv))

structure Local (l : Bool) (k : ι → Fin 4) (A B C : Matrix ι ι ℂ) : Prop where
  iso : Aᴴ * A + Bᴴ * B = 1
  kernel : ∀ x y, (∃ z, A *ᵥ z = x ∧ B *ᵥ z = y) ↔
    C *ᵥ y = diagonal (slope l ∘ k) *ᵥ (C *ᵥ x)

namespace Local

theorem split (h : Local l k A B C) (hc : C.det = 0) :
    A.det = 0 ∧ B.det = 0 ∧ ‖A‖ = 1 ∧ ‖B‖ = 1 := by
  obtain ⟨v,hv,he⟩ := exists_mulVec_eq_zero_iff.mpr hc
  obtain ⟨w,hw,hw'⟩ := (h.kernel 0 v).mpr (by rw [he,mulVec_zero,mulVec_zero])
  obtain ⟨z,hz,hz'⟩ := (h.kernel v 0).mpr (by rw [he,mulVec_zero,mulVec_zero])
  have ha : A.det = 0 := exists_mulVec_eq_zero_iff.mp
    ⟨w, fun hu => hv (by rw [← hw',hu,mulVec_zero]), hw⟩
  have hb : B.det = 0 := exists_mulVec_eq_zero_iff.mp
    ⟨z, fun hu => hv (by rw [← hz,hu,mulVec_zero]), hz'⟩
  exact ⟨ha,hb,extreme h.iso hb,extreme ((add_comm _ _).trans h.iso) ha⟩

theorem relation (h : Local l k A B C) :
    C * B = diagonal (slope l ∘ k) * (C * A) := by
  apply Matrix.mulVec_injective
  funext z
  rw [← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec]
  exact (h.kernel _ _).mp ⟨z,rfl,rfl⟩

theorem regular (h : Local l k A B C) (hc : C.det ≠ 0) :
    A.det ≠ 0 ∧ B.det ≠ 0 ∧ B.det = (∏ i, slope l (k i)) * A.det := by
  have ha : A.det ≠ 0 := by
    intro hz
    obtain ⟨v,hv,he⟩ := exists_mulVec_eq_zero_iff.mpr hz
    have hh := (h.kernel _ _).mp ⟨v,he,rfl⟩
    rw [mulVec_zero,mulVec_zero] at hh
    have hb : B *ᵥ v = 0 := by
      by_contra ht
      exact hc (exists_mulVec_eq_zero_iff.mp ⟨_,ht,hh⟩)
    have hu := lengths h.iso v
    rw [hb,he,len_zero] at hu
    nlinarith [len_pos hv]
  have he := congrArg Matrix.det h.relation
  rw [det_mul,det_mul,det_mul,det_diagonal] at he
  have hb : B.det = (∏ i, slope l (k i)) * A.det := by
    apply mul_left_cancel₀ hc
    rw [he]
    change _ = C.det * ((∏ i, (slope l ∘ k) i) * A.det)
    ring
  exact ⟨ha,hb.symm ▸ mul_ne_zero (Finset.prod_ne_zero_iff.mpr
    (fun i _ => slope_ne l (k i))) ha,hb⟩

end Local
end GHUX.Boundary
