/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.BoundaryMass
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Ranks of the two projections and normalized spectrum

The identification of each projected kernel with that of the familiar forms follows from the
characterization of the light image. The diagonalization after varying the orthonormal basis of
that image is formalized. Singular blocks and any finite dimension are allowed.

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
open scoped ComplexOrder

def realDiag (x : ι → ℝ) : Matrix ι ι ℂ := diagonal (fun i => (x i : ℂ))

def Realized (l : Bool) (x : ι → ℝ) := ∃ (k : ι → Fin 4) (A B C : Matrix ι ι ℂ),
  Local l k A B C ∧ Aᴴ * A = realDiag x

private theorem nullity (hi : Aᴴ * A + Bᴴ * B = 1)
    (he : ∀ x, C *ᵥ x = 0 ↔ ∃ z, A *ᵥ z = 0 ∧ B *ᵥ z = x) :
    Module.finrank ℂ (LinearMap.ker A.mulVecLin) =
      Module.finrank ℂ (LinearMap.ker C.mulVecLin) := by
  let f : LinearMap.ker A.mulVecLin →ₗ[ℂ] LinearMap.ker C.mulVecLin :=
    (B.mulVecLin.domRestrict _).codRestrict _ (fun z =>
      (he _).mpr ⟨z.val,z.property,rfl⟩)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have ha : A *ᵥ z.val = 0 := z.property
    have hb : B *ᵥ z.val = 0 := congrArg Subtype.val hz
    apply Subtype.ext
    have hh := lengths hi z.val
    rw [ha,hb,len_zero] at hh
    by_contra hn
    have hp := len_pos (v := z.val) hn
    nlinarith
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨z,ha,hb⟩ := (he x.val).mp x.property
    exact ⟨⟨z,ha⟩,Subtype.ext hb⟩
  exact (LinearEquiv.ofBijective f ⟨hf,hs⟩).finrank_eq

namespace Local

theorem ranks (h : Local l k A B C) : A.rank = C.rank ∧ B.rank = C.rank := by
  have ha : ∀ x, C *ᵥ x = 0 ↔ ∃ z, A *ᵥ z = 0 ∧ B *ᵥ z = x := by
    intro x
    rw [h.kernel,mulVec_zero,mulVec_zero]
  have hb : ∀ x, C *ᵥ x = 0 ↔ ∃ z, B *ᵥ z = 0 ∧ A *ᵥ z = x := by
    intro x
    simp_rw [and_comm (a := B *ᵥ _ = 0)]
    rw [h.kernel,mulVec_zero]
    constructor
    · intro he
      rw [he,mulVec_zero]
    · intro he
      funext i
      have hh := congrFun he.symm i
      rw [mulVec_diagonal,Pi.zero_apply] at hh
      exact (mul_eq_zero.mp hh).resolve_left (slope_ne l (k i))
  have va := A.mulVecLin.finrank_range_add_finrank_ker
  have vb := B.mulVecLin.finrank_range_add_finrank_ker
  have vc := C.mulVecLin.finrank_range_add_finrank_ker
  rw [nullity h.iso ha] at va
  rw [nullity ((add_comm _ _).trans h.iso) hb] at vb
  exact ⟨Nat.add_right_cancel (va.trans vc.symm),Nat.add_right_cancel (vb.trans vc.symm)⟩

theorem rotate (h : Local l k A B C) {Q : Matrix ι ι ℂ} (hq : Qᴴ*Q = 1) :
    Local l k (A*Q) (B*Q) C := by
  refine ⟨?_,fun x y => ?_⟩
  · rw [conjTranspose_mul,conjTranspose_mul]
    calc
      _ = Qᴴ * (Aᴴ * A + Bᴴ * B) * Q := by
        simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
      _ = _ := by rw [h.iso,Matrix.mul_one,hq]
  · rw [← h.kernel]
    constructor
    · rintro ⟨z,rfl,rfl⟩
      exact ⟨Q *ᵥ z,mulVec_mulVec ..,mulVec_mulVec ..⟩
    · rintro ⟨z,rfl,rfl⟩
      refine ⟨Qᴴ *ᵥ z,?_⟩
      rw [← mulVec_mulVec,← mulVec_mulVec,mulVec_mulVec z,
        mul_eq_one_comm.mp hq,one_mulVec]
      exact ⟨rfl,rfl⟩

theorem second_gram {x : ι → ℝ} (h : Local l k A B C) (hx : Aᴴ*A = realDiag x) :
    Bᴴ*B = realDiag (fun i => 1 - x i) := by
  have he := h.iso
  rw [hx] at he
  apply add_left_cancel (a := realDiag x)
  rw [he,realDiag,realDiag,diagonal_add]
  simp [diagonal_one]

theorem bounds {x : ι → ℝ} (h : Local l k A B C) (hx : Aᴴ*A = realDiag x) (i : ι) :
    0 ≤ x i ∧ x i ≤ 1 := by
  have ha := (posSemidef_conjTranspose_mul_self A).diag_nonneg (i := i)
  have hb := (posSemidef_conjTranspose_mul_self B).diag_nonneg (i := i)
  rw [hx,realDiag,diagonal_apply_eq] at ha
  rw [h.second_gram hx,realDiag,diagonal_apply_eq] at hb
  exact ⟨(Complex.nonneg_iff.mp ha).1,sub_nonneg.mp (Complex.nonneg_iff.mp hb).1⟩

end Local

theorem realized_basis (l : Bool) (x : ι → ℝ) : Realized l x ↔
    ∃ (k : ι → Fin 4) (A B C Q : Matrix ι ι ℂ), Local l k A B C ∧
      Qᴴ*Q = 1 ∧ Qᴴ*(Aᴴ*A)*Q = realDiag x := by
  constructor
  · rintro ⟨j,M,N,D,h,he⟩
    exact ⟨j,M,N,D,1,h,by simp,by simpa using he⟩
  · rintro ⟨j,M,N,D,Q,h,hq,he⟩
    refine ⟨j,_,_,D,h.rotate hq,?_⟩
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Qᴴ Mᴴ M,he]

theorem product_left (U V : unitaryGroup ι ℂ) (A : Matrix ι ι ℂ)
    {u G : ℝ} (hu : 0 < u) (hg : 0 < G) :
    let M := mass U V u G A
    (((u^2 * G^2 : ℝ):ℂ)⁻¹) • (M * Mᴴ) =
      (U : Matrix ι ι ℂ) * (Aᴴ*A) * (U : Matrix ι ι ℂ)ᴴ := by
  have hv : (V : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)ᴴ = 1 := V.property.2
  dsimp only [mass]
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_smul,conjTranspose_conjTranspose,
    Complex.star_def,Complex.conj_ofReal,Matrix.mul_assoc,← Matrix.mul_assoc
    (V : Matrix ι ι ℂ),hv,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,mul_assoc,
    ← Complex.ofReal_mul,← sq,mul_pow,inv_mul_cancel₀ (by positivity),one_smul]
  simp only [Matrix.mul_assoc]
end GHUX.Boundary
