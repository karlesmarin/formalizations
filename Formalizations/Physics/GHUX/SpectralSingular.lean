/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.SpectralBaseline

/-!
# The six singular values of D and the uniform separation

The complete list of roots of DᴴD is identified. A triangular multiplication relates its
determinant to the polynomial of the matrix without insertions. The two strict inequalities of the
separation lemma are proved without using estimates of trigonometric vectors.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Gap
open Matrix GHUX.Spectral Parameters GHUX.RingMatrix
open scoped ComplexOrder
noncomputable section

private theorem to_gram {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (D : Matrix ι κ ℂ) {z : ℂ} (hz : z ≠ 0)
    (h : (fromBlocks (0 : Matrix ι ι ℂ) D Dᴴ (0 : Matrix κ κ ℂ)).charpoly.eval z = 0) :
    (Dᴴ*D).charpoly.eval (z^2) = 0 := by
  let X := z • (1 : Matrix ι ι ℂ)
  let Y := z • (1 : Matrix κ κ ℂ)
  have he : scalar (ι ⊕ κ) z - fromBlocks (0 : Matrix ι ι ℂ) D Dᴴ (0 : Matrix κ κ ℂ) =
      fromBlocks X (-D) (-Dᴴ) Y := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [X,Y,scalar_apply,diagonal_apply,Matrix.one_apply]
  have hxy : X*D = D*Y := by simp [X,Y]
  have hy : Y*Y = scalar κ (z^2) := by
    rw [show Y = _ from rfl,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      smul_smul,← sq]
    ext i j
    by_cases h : i = j <;> simp [h]
  have hm : fromBlocks X (-D) (-Dᴴ) Y * fromBlocks 1 D 0 Y =
      fromBlocks X 0 (-Dᴴ) (scalar κ (z^2) - Dᴴ*D) := by
    simp [fromBlocks_multiply,hxy,hy,sub_eq_neg_add]

  rw [eval_charpoly,he] at h
  have hd := congrArg Matrix.det hm
  rw [det_mul,h,zero_mul,det_fromBlocks_zero₁₂] at hd
  rw [eval_charpoly]
  exact (mul_eq_zero.mp hd.symm).resolve_left (by simp [X,hz])

variable {p : Parameters}

theorem gram_root (hp : Box p) (j : Fin 6) :
    (p.Dmatrixᴴ*p.Dmatrix).charpoly.eval (root hp j:ℂ) = 0 := by
  rw [← sigma_sq hp j,Complex.ofReal_pow]
  apply to_gram _ (by exact_mod_cast (lt_trans (show (0:ℝ) < 1/8 by norm_num) (sigma_bounds hp j).1).ne')
  have he : p.initial.unitMatrix = fromBlocks 0 p.Dmatrix p.Dmatrixᴴ 0 := by
    rw [adjoint]
    simp [unitMatrix,initial,model,GHUX.Propagator.mass,Dmatrix]
    constructor <;> funext i <;> simp [RingMatrix.p,rsite]
  rw [← he]
  exact (zero_pair hp j).1

def squared (p : Parameters) :=
  Weyl.levels (Matrix.posSemidef_conjTranspose_mul_self p.Dmatrix).1
    (by simp : Fintype.card (Fin 6) = 6)

theorem gram_list (hp : Box p) : squared p = root hp ∘ Fin.rev := by
  apply Weyl.recognize (Matrix.posSemidef_conjTranspose_mul_self p.Dmatrix).1
  · intro i j hij
    exact increasing hp (Fin.rev_lt_rev.mpr hij)
  · intro i
    exact gram_root hp _

def singular (p : Parameters) (j : Fin 6) := Real.sqrt (squared p j.rev)

theorem singular_eq (hp : Box p) (j : Fin 6) : singular p j = sigma hp j := by
  rw [singular,gram_list hp,Function.comp_apply,Fin.rev_rev]
  rfl

theorem spectral_separation (hp : Box p) :
    1/Real.sqrt 56 < singular p 0 ∧
    ∀ i : Fin 5, 8/1000 < (singular p i.succ)^2 - (singular p i.castSucc)^2 := by
  simp only [singular_eq hp,sigma_sq]
  exact ⟨sigma_min hp 0,successive hp⟩

end
end GHUX.Spectral.Gap
