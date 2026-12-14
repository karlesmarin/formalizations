/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SectorCore
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Conservative network by site signs

A real bipartite coupling is characterized by the symmetry and the grading relation. When ordered
by sign the blocks qI, D, Dᵀ and −qI are recovered. Invertibility is proved for q>0 and the
compression is translated to the selection of rows and columns by coordinate inclusions.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Sector
open Matrix
open scoped ComplexConjugate

variable {S E I : Type*} [Fintype S] [Fintype E] [Fintype I]
variable [DecidableEq S] [DecidableEq I]
variable {p : ℂ} {b : S → ℂ} {j : S → ℝ} {g : I → ℝ}
variable {H : Matrix I I ℝ} {q : ℝ}

structure Network (g : I → ℝ) (q : ℝ) (H : Matrix I I ℝ) : Prop where
  sign : ∀ i, g i*g i = 1
  sym : Hᵀ = H
  grade : diagonal g * H + H * diagonal g = (2*q) • (1 : Matrix I I ℝ)

def bipartite {L R : Type*} [DecidableEq L] [DecidableEq R]
    (q : ℝ) (D : Matrix L R ℝ) :=
  fromBlocks (q • (1 : Matrix L L ℝ)) D Dᵀ ((-q) • (1 : Matrix R R ℝ))

def side {L R : Type*} : L ⊕ R → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

theorem bipartite_network {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (q : ℝ) (D : Matrix L R ℝ) : Network side q (bipartite q D) where
  sign := by rintro (i|i) <;> simp [side]
  sym := by simp [bipartite,fromBlocks_transpose]
  grade := by
    ext i k
    rw [Matrix.add_apply,diagonal_mul,mul_diagonal]
    cases i <;> cases k <;> simp [side,bipartite,Matrix.one_apply] <;> (try split) <;> ring

namespace Network

theorem nonsingular (h : Network g q H) (hq : 0 < q) : IsUnit H.det := by
  rw [isUnit_iff_ne_zero,Ne,← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v,hv,he⟩
  have hh := congrArg (fun M => v ⬝ᵥ (M *ᵥ v)) h.grade
  have hk : v ᵥ* H = 0 := by rw [← h.sym,vecMul_transpose,he]
  change v ⬝ᵥ ((diagonal g*H+H*diagonal g) *ᵥ v) =
    v ⬝ᵥ (((2*q) • (1 : Matrix I I ℝ)) *ᵥ v) at hh
  rw [add_mulVec,← mulVec_mulVec,← mulVec_mulVec,he,mulVec_zero,zero_add,
    dotProduct_mulVec,hk,zero_dotProduct,smul_mulVec,one_mulVec,dotProduct_smul,
    smul_eq_mul] at hh
  exact hv (dotProduct_self_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (by positivity)))

theorem same_side (h : Network g q H) (i k : I) (he : g i = g k) :
    H i k = q * g i * (1:Matrix I I ℝ) i k := by
  have hh := congrArg (fun A => A i k) h.grade
  simp only [Matrix.add_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul,← he] at hh
  linear_combination (g i/2)*hh - H i k*h.sign i

theorem reorder (h : Network g q H) :
    let e := Equiv.sumCompl (fun i => g i = 1)
    let D : Matrix {i // g i = 1} {i // ¬ g i = 1} ℝ :=
      H.submatrix (fun i => i.1) (fun i => i.1)
    H.submatrix e e = bipartite q D := by
  have hn (i : {i // ¬ g i = 1}) : g i = -1 := by
    have hh := h.sign i
    exact (sq_eq_one_iff.mp (by rw [sq]; exact hh)).resolve_left i.property
  ext i k
  rcases i with i|i <;> rcases k with k|k
  · change H i.val k.val = q * (1 : Matrix {i // g i = 1} {i // g i = 1} ℝ) i k
    rw [h.same_side _ _ (i.property.trans k.property.symm),i.property,mul_one]
    simp [Matrix.one_apply,Subtype.ext_iff]
  · rfl
  · exact congrArg (fun A => A k.val i.val) h.sym
  · change H i.val k.val = -q * (1 : Matrix {i // ¬ g i = 1} {i // ¬ g i = 1} ℝ) i k
    rw [h.same_side _ _ ((hn i).trans (hn k).symm),hn i,mul_neg_one]
    simp [Matrix.one_apply,Subtype.ext_iff]

end Network

def liftReal (M : Matrix I E ℝ) : Matrix I E ℂ := M.map Complex.ofReal
def pick (f : E → I) : Matrix I E ℂ :=
  (1 : Matrix I I ℂ).submatrix (Equiv.refl I) f

omit [Fintype S] [Fintype E] [Fintype I] [DecidableEq S] [DecidableEq I] in
theorem lift_apply (M : Matrix I E ℝ) (i : I) (k : E) :
    liftReal M i k = (M i k:ℂ) := rfl

omit [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq I] in
theorem lift_mul (A : Matrix S I ℝ) (B : Matrix I E ℝ) :
    liftReal (A*B) = liftReal A*liftReal B := by
  ext i k
  simp [liftReal,Matrix.mul_apply]

omit [Fintype I] in
theorem lift_one (I : Type*) [DecidableEq I] :
    liftReal (1 : Matrix I I ℝ) = 1 := by
  ext i k
  simp [liftReal,Matrix.one_apply,apply_ite Complex.ofReal]

omit [Fintype I] [DecidableEq I] in
theorem lift_adjoint (hs : Hᵀ = H) : (liftReal H)ᴴ = liftReal H := by
  ext i k
  have he : H k i = H i k := congrArg (fun A => A i k) hs
  simp [liftReal,he]

omit [Fintype S] [Fintype E] [DecidableEq S] in
theorem selected (C : Matrix I I ℂ) (s : S → I) (e : E → I) :
    (pick s)ᴴ * C * pick e = C.submatrix s e := by
  rw [pick,pick,conjTranspose_submatrix,conjTranspose_one,
    Matrix.one_submatrix_mul,Matrix.mul_submatrix_one]
  rfl

def observed (H : Matrix I I ℝ) (s : S → I) (e : E → I) (b : S → ℂ) :=
  active (liftReal H) (pick s) (pick e) b

def field (H : Matrix I I ℝ) (s : S → I) (e : E → I) := (liftReal H⁻¹).submatrix s e

theorem network_kernel (h : Network g q H) (hq : 0 < q) (hb : HalfPlane b)
    (s : S → I) (e : E → I) (v : E → ℂ) :
    observed H s e b *ᵥ v = 0 ↔ field H s e *ᵥ v = 0 := by
  obtain ⟨p,hp⟩ := hb
  have hc : liftReal H * liftReal H⁻¹ = 1 := by
    rw [← lift_mul,mul_nonsing_inv _ (h.nonsingular hq),lift_one]
  have hs := lift_adjoint (H := H⁻¹) (by rw [transpose_nonsing_inv,h.sym])
  rw [observed,active_kernel hc hs hp,feed,selected,field]

end GHUX.Sector
