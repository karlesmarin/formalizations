/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.BoundaryProfile

/-!
# Equivalence with the Gram form and prescribed eigenvalues

In the regular case one passes from the two projections to an operator T with real diagonal Gram
matrix. The similarity of T to the diagonal of slopes is obtained by multiplication of the
familiar forms. The converse constructs the local projections without resorting to an external
singular value decomposition.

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
variable {x : ι → ℝ}

def odds (x : ι → ℝ) (i : ι) := (1-x i)/x i
def Interior (x : ι → ℝ) := ∀ i, 0 < x i ∧ x i < 1

def Chart (l : Bool) (k : ι → Fin 4) (r : ι → ℝ) :=
  ∃ (T J : Matrix ι ι ℂ), J.det ≠ 0 ∧
    J*T = diagonal (slope l ∘ k)*J ∧ Tᴴ*T = realDiag r

def roots (x : ι → ℝ) := realDiag (fun i => Real.sqrt (x i))

omit [Fintype ι] [DecidableEq ι] in
theorem odds_pos (h : Interior x) (i : ι) : 0 < odds x i :=
  div_pos (sub_pos.mpr (h i).2) (h i).1

theorem roots_unit (h : Interior x) : IsUnit (roots x).det := by
  rw [roots,realDiag,det_diagonal]
  apply isUnit_iff_ne_zero.mpr
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (h i).1).ne'

omit [Fintype ι] in
theorem roots_adj (x : ι → ℝ) : (roots x)ᴴ = roots x := by
  simp [roots,realDiag,diagonal_conjTranspose,Pi.star_def]

theorem roots_square (h : Interior x) : roots x * roots x = realDiag x := by
  rw [roots,realDiag,diagonal_mul_diagonal,realDiag]
  congr 1
  funext i
  rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (h i).1.le]

theorem roots_complement (h : Interior x) :
    roots x * realDiag (odds x) * roots x = realDiag (fun i => 1 - x i) := by
  rw [roots,realDiag,realDiag,diagonal_mul_diagonal,diagonal_mul_diagonal,realDiag]
  congr 1
  funext i
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,odds]
  have hi := (h i).1
  have he := Real.sq_sqrt hi.le
  congr 1
  field_simp
  linear_combination (1-x i)*he

private theorem scale_gram {U V D : Matrix ι ι ℂ}
    (hu : IsUnit U.det) (he : Vᴴ*V = Uᴴ*D*U) :
    (V*U⁻¹)ᴴ*(V*U⁻¹) = D := by
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Vᴴ V,he]
  simp only [← Matrix.mul_assoc,← conjTranspose_mul,mul_nonsing_inv U hu,
    conjTranspose_one,Matrix.one_mul]
  rw [Matrix.mul_assoc,mul_nonsing_inv U hu,Matrix.mul_one]

theorem to_chart (h : Local l k A B C) (hx : Aᴴ*A = realDiag x) (hi : Interior x) :
    Chart l k (odds x) := by
  let U := A * (roots x)⁻¹
  let V := B * (roots x)⁻¹
  have hu : Uᴴ*U = 1 := by
    apply scale_gram (roots_unit hi)
    rw [roots_adj,Matrix.mul_one,roots_square hi,hx]
  have hv : Vᴴ*V = realDiag (odds x) := by
    apply scale_gram (roots_unit hi)
    rw [roots_adj,roots_complement hi,h.second_gram hx]
  have hc : C.det ≠ 0 := by
    intro hz
    have hh := det_ne_zero_of_left_inverse hu
    apply hh
    rw [show U = A*(roots x)⁻¹ from rfl,det_mul,(h.split hz).1,zero_mul]
  have he : C * V = diagonal (slope l ∘ k) * (C * U) := by
    unfold V U
    simp only [← Matrix.mul_assoc, h.relation]
  refine ⟨Uᴴ*V,C*U,?_,?_,?_⟩
  · rw [det_mul]
    exact mul_ne_zero hc (det_ne_zero_of_left_inverse hu)
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc U,mul_eq_one_comm.mp hu,Matrix.one_mul,he]
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc U,mul_eq_one_comm.mp hu,Matrix.one_mul,hv]

theorem of_chart (hi : Interior x) (h : Chart l k (odds x)) : Realized l x := by
  obtain ⟨T,J,hj,he,ht⟩ := h
  have hh : (roots x)ᴴ * roots x = realDiag x := by rw [roots_adj,roots_square hi]
  refine ⟨k,roots x,T * roots x,J,?_,hh⟩
  apply local_of_regular (roots_unit hi).ne_zero hj
  · rw [hh,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Tᴴ T,ht,
      roots_adj,roots_complement hi,realDiag,realDiag,diagonal_add]
    simp
  · rw [← Matrix.mul_assoc,he,Matrix.mul_assoc]

end GHUX.Boundary
