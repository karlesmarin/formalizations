/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Sector
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Compression of sources by Woodbury and Schur complement

In the system with crossed blocks iH and conjugate diagonals, the sites without source are
eliminated. The active block is expressed in terms of F and K. It is used that H has a Hermitian
inverse and that the diagonal of sources and K are invertible. The identity does not presuppose a
common phase.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

noncomputable section
namespace GHUX.Sector
open Matrix
open scoped ComplexConjugate

variable {S E I : Type*} [Fintype S] [Fintype E] [Fintype I]
variable {p : ℂ} {b : S → ℂ} {A T : Matrix S S ℂ} {F : Matrix S E ℂ}
variable {C H : Matrix I I ℂ} {J : Matrix I S ℂ} {Q : Matrix I E ℂ}

def twice (J : Matrix I S ℂ) := fromBlocks J (0 : Matrix I S ℂ) 0 J

def free (H : Matrix I I ℂ) := fromBlocks (0 : Matrix I I ℂ)
  (Complex.I • H) (Complex.I • H) (0 : Matrix I I ℂ)

def back (C : Matrix I I ℂ) := fromBlocks (0 : Matrix I I ℂ)
  ((-Complex.I) • C) ((-Complex.I) • C) (0 : Matrix I I ℂ)

def dressed (H : Matrix I I ℂ) (J : Matrix I S ℂ) (b : S → ℂ) [DecidableEq S] :=
  fromBlocks (J * diagonal b * Jᴴ) (Complex.I • H) (Complex.I • H)
    (J * diagonal (fun i => conj (b i)) * Jᴴ)

def blockPair (A B : Matrix S S ℂ) := fromBlocks A (0 : Matrix S S ℂ) 0 B

def feed (C : Matrix I I ℂ) (J : Matrix I S ℂ) (Q : Matrix I E ℂ) := Jᴴ*C*Q

def restrict (C : Matrix I I ℂ) (J : Matrix I S ℂ) := Jᴴ*C*J

variable [DecidableEq S] [DecidableEq I]

private theorem right_unit {A B : Matrix S S ℂ} (h : A*B = 1) :
    IsUnit A ∧ A⁻¹ = B := by
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr ?_,Matrix.inv_eq_right_inv h⟩
  apply isUnit_iff_ne_zero.mpr
  have hh := congrArg Matrix.det h
  rw [det_mul,det_one] at hh
  exact left_ne_zero_of_mul (hh ▸ one_ne_zero : A.det * B.det ≠ 0)

private theorem free_inv (h : H*C = 1) : IsUnit (free H) ∧ (free H)⁻¹ = back C := by
  apply right_unit
  simp only [free,back,fromBlocks_multiply,Matrix.smul_mul,Matrix.mul_smul,Matrix.zero_mul,
    Matrix.mul_zero,zero_add,add_zero,smul_smul,h,_root_.neg_mul,Complex.I_mul_I,neg_neg,one_smul,
    smul_zero,fromBlocks_one]

omit [DecidableEq I] in
private theorem diag_inv (hb : ∀ i, b i ≠ 0) :
    diagonal (fun i => (b i)⁻¹) * diagonal b = 1 ∧
    diagonal b * diagonal (fun i => (b i)⁻¹) = 1 := by
  constructor <;> rw [diagonal_mul_diagonal] <;> simp [hb,diagonal_one]

private theorem schur (U V Y Z : Matrix S S ℂ) (h1 : U*V = 1) (h2 : V*U = 1)
    (hk : IsUnit (Z-Y*V*Y).det) :
    IsUnit (fromBlocks U Y Y Z) ∧
    (fromBlocks U Y Y Z)⁻¹.toBlocks₂₂ = (Z-Y*V*Y)⁻¹ := by
  let : Invertible U := ⟨V,h2,h1⟩
  have hh : IsUnit (Z-Y*⅟U*Y) := (isUnit_iff_isUnit_det _).mpr hk
  let := hh.invertible
  let := fromBlocks₁₁Invertible U Y Y Z
  refine ⟨isUnit_of_invertible _,?_⟩
  rw [← invOf_eq_nonsing_inv,invOf_fromBlocks₁₁_eq,toBlocks_fromBlocks₂₂,
    invOf_eq_nonsing_inv]
  rfl

def sourcePair (b : S → ℂ) := blockPair (diagonal b) (diagonal (fun i => conj (b i)))

private theorem pair_inv (hb : ∀ i, b i ≠ 0) :
    IsUnit (sourcePair b) ∧ (sourcePair b)⁻¹ =
      blockPair (diagonal (fun i => (b i)⁻¹)) (diagonal (fun i => (conj (b i))⁻¹)) := by
  apply right_unit
  have hc : ∀ i, (fun i => conj (b i)) i ≠ 0 := by simpa using hb
  simp only [sourcePair,blockPair,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,
    zero_add,(diag_inv hb).2,(diag_inv hc).2,fromBlocks_one]

omit [DecidableEq I] in
private theorem core_block (hb : ∀ i, b i ≠ 0)
    (hk : IsUnit (core b (restrict C J)).det) :
    IsUnit ((sourcePair b)⁻¹ + (twice J)ᴴ * back C * twice J) ∧
    ((sourcePair b)⁻¹ + (twice J)ᴴ * back C * twice J)⁻¹.toBlocks₂₂ =
      (core b (restrict C J))⁻¹ := by
  let Y := (-Complex.I) • restrict C J
  let Z := diagonal (fun i => (conj (b i))⁻¹)
  have he : Z-Y*diagonal b*Y = core b (restrict C J) := by
    simp only [core,Z,Y,Matrix.smul_mul,Matrix.mul_smul,smul_smul,neg_mul_neg,
      Complex.I_mul_I,neg_one_smul,sub_neg_eq_add]
  have hi := schur _ _ Y Z (diag_inv hb).1 (diag_inv hb).2 (by rw [he]; exact hk)
  rw [he] at hi
  rw [(pair_inv hb).2]
  simp only [blockPair,twice,back,fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,
    Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_smul,Matrix.smul_mul,smul_zero,zero_add,add_zero,
    fromBlocks_add]
  exact hi

omit [DecidableEq S] [DecidableEq I] in
private theorem insertion (Z : Matrix (S ⊕ S) (S ⊕ S) ℂ) :
    (back C - back C * twice J * Z * (twice J)ᴴ * back C).toBlocks₁₁ =
      C * J * Z.toBlocks₂₂ * Jᴴ * C := by
  change (back C).toBlocks₁₁ - (back C * twice J * Z * (twice J)ᴴ * back C).toBlocks₁₁ = _
  rw [← fromBlocks_toBlocks Z]
  simp only [twice,back,fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,
    Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_smul,Matrix.smul_mul,zero_add,add_zero,
    smul_smul,neg_mul_neg,Complex.I_mul_I,neg_one_smul,zero_sub,neg_neg,
    toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₂₂]

def active (H : Matrix I I ℂ) (J : Matrix I S ℂ) (Q : Matrix I E ℂ) (b : S → ℂ) :=
  Qᴴ * (dressed H J b)⁻¹.toBlocks₁₁ * Q

theorem woodbury (hc : H*C = 1) (hb : ∀ i, b i ≠ 0)
    (hk : IsUnit (core b (restrict C J)).det) :
    (dressed H J b)⁻¹.toBlocks₁₁ = C * J * (core b (restrict C J))⁻¹ * Jᴴ * C := by
  have he : dressed H J b = free H + twice J * sourcePair b * (twice J)ᴴ := by
    simp only [dressed,free,twice,sourcePair,blockPair,fromBlocks_conjTranspose,conjTranspose_zero,
      fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,fromBlocks_add]
  obtain ⟨hu,hi⟩ := free_inv hc
  obtain ⟨hz,hw⟩ := core_block hb hk
  rw [he,add_mul_mul_inv_eq_sub _ _ _ _ hu (pair_inv hb).1 (by rwa [hi]),hi,insertion,hw]

omit [Fintype E] in
theorem factorization (hc : H*C = 1) (hs : Cᴴ = C) (hb : ∀ i, b i ≠ 0)
    (hk : IsUnit (core b (restrict C J)).det) (Q : Matrix I E ℂ) :
    active H J Q b = response (feed C J Q) b (restrict C J) := by
  rw [active,woodbury hc hb hk,response,feed]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,hs,Matrix.mul_assoc]

omit [DecidableEq I] [DecidableEq S] [Fintype S] in
theorem restriction_sym (hs : Cᴴ = C) (J : Matrix I S ℂ) : (restrict C J)ᴴ = restrict C J := by
  simp only [restrict,conjTranspose_mul,conjTranspose_conjTranspose,hs,Matrix.mul_assoc]

theorem active_kernel (hc : H*C = 1) (hs : Cᴴ = C) (hb : Positive p b)
    (J : Matrix I S ℂ) (Q : Matrix I E ℂ) (v : E → ℂ) :
    active H J Q b *ᵥ v = 0 ↔ feed C J Q *ᵥ v = 0 := by
  have ht := restriction_sym hs J
  rw [factorization hc hs hb.ne (core_positive hb ht).nonsingular]
  exact sector_kernel hb ht _ _

end GHUX.Sector
