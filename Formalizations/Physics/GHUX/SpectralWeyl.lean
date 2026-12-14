/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
-/
module

public import Formalizations.Physics.GHUX.Columns
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Monotonicity by quadratic forms in an ordered basis

The Weyl bound is proved for Hermitian matrices with a bounded real diagonal perturbation. The
two spectral subspaces are compared at a common vector obtained by annulling n−1 coordinates.
Simple eigenvalues are not assumed.

## References

* GHU X (Carles Marín, in preparation).
-/

@[expose] public section

namespace GHUX.Spectral.Weyl
open scoped InnerProductSpace ComplexConjugate
open Matrix
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {n : ℕ}

private theorem energy (A : E →ₗ[ℂ] E) (u : OrthonormalBasis (Fin n) ℂ E)
    (a : Fin n → ℝ) (ha : ∀ i, A (u i) = (a i:ℂ) • u i) (x : E) :
    (⟪x,A x⟫_ℂ).re = ∑ i, a i*‖u.repr x i‖^2 := by
  conv_lhs => arg 1; rhs; arg 2; rw [← u.sum_repr x]
  rw [map_sum,inner_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,ha,inner_smul_right,inner_smul_right,
    ← inner_conj_symm,← u.repr_apply_apply]
  rw [mul_left_comm,Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_mul,
    Complex.ofReal_re]

variable [FiniteDimensional ℂ E]

theorem common (hn : Module.finrank ℂ E = n) (u v : OrthonormalBasis (Fin n) ℂ E)
    (j : Fin n) : ∃ x : E, x ≠ 0 ∧
      (∀ i, j < i → u.repr x i = 0) ∧ (∀ i, i < j → v.repr x i = 0) := by
  let L : E →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun x i => if j < i then u.repr x i else if i < j then v.repr x i else 0
      map_add' := by
        intro x y
        ext i
        by_cases h : j < i <;> by_cases k : i < j <;> simp [h,k]
      map_smul' := by
        intro c x
        ext i
        by_cases h : j < i <;> by_cases k : i < j <;> simp [h,k] }
  have hns : ¬ Function.Surjective L := by
    intro hs
    obtain ⟨x,hx⟩ := hs (fun _ => 1)
    have h := congrFun hx j
    simp [L] at h
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hn]),
    injective_iff_map_eq_zero] at hns
  push Not at hns
  obtain ⟨x,hz,hx⟩ := hns
  refine ⟨x,hx,fun i hi => ?_,fun i hi => ?_⟩
  · simpa [L,hi] using congrFun hz i
  · simpa [L,hi,not_lt.mpr hi.le] using congrFun hz i

theorem upper (hn : Module.finrank ℂ E = n) (A B : E →ₗ[ℂ] E)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (r : ℝ)
    (h : ∀ x, (⟪x,A x⟫_ℂ).re ≤ (⟪x,B x⟫_ℂ).re + r*‖x‖^2)
    (j : Fin n) : hA.eigenvalues hn j ≤ hB.eigenvalues hn j + r := by
  let u := hA.eigenvectorBasis hn
  let v := hB.eigenvectorBasis hn
  obtain ⟨x,hx,hu,hv⟩ := common hn u v j
  have ha : hA.eigenvalues hn j * ‖x‖^2 ≤ (⟪x,A x⟫_ℂ).re := by
    rw [GHUX.Envelope.parseval u,energy A u _ (hA.apply_eigenvectorBasis hn),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rcases le_or_gt i j with hi|hi
    · exact mul_le_mul_of_nonneg_right (hA.eigenvalues_antitone hn hi) (sq_nonneg _)
    · rw [hu i hi]; simp
  have hb : (⟪x,B x⟫_ℂ).re ≤ hB.eigenvalues hn j * ‖x‖^2 := by
    rw [GHUX.Envelope.parseval v,energy B v _ (hB.apply_eigenvectorBasis hn),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rcases le_or_gt j i with hi|hi
    · exact mul_le_mul_of_nonneg_right (hB.eigenvalues_antitone hn hi) (sq_nonneg _)
    · rw [hv i hi]; simp
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hx))
  rw [add_mul]
  exact ha.trans ((h x).trans (add_le_add_left hb _))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}

def levels (hA : A.IsHermitian) (hn : Fintype.card ι = n) (i : Fin n) :=
  hA.eigenvalues₀ (Fin.cast hn.symm i)

theorem ordered (hA : A.IsHermitian) (hn : Fintype.card ι = n) :
    Antitone (levels hA hn) := by
  subst n
  exact hA.eigenvalues₀_antitone

private theorem perturbation (A : Matrix ι ι ℂ) (d : ι → ℝ)
    (x : EuclideanSpace ℂ ι) :
    (⟪x,toEuclideanLin (A + diagonal (fun i => (d i:ℂ))) x⟫_ℂ).re =
      (⟪x,toEuclideanLin A x⟫_ℂ).re + ∑ i, d i * ‖x i‖^2 := by
  rw [map_add,LinearMap.add_apply,inner_add_right,Complex.add_re]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ((diagonal (fun i => (d i:ℂ)) *ᵥ x.ofLp) ⬝ᵥ star x.ofLp).re = _
  rw [dotProduct,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal,Pi.star_apply,Complex.star_def,mul_assoc,Complex.mul_conj',
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

theorem sandwich (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hn : Fintype.card ι = n) (d : ι → ℝ) (r : ℝ)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ r)
    (he : B = A + diagonal (fun i => (d i:ℂ))) (i : Fin n) :
    levels hA hn i ≤ levels hB hn i ∧ levels hB hn i ≤ levels hA hn i + r := by
  subst B
  subst n
  let ha := isSymmetric_toEuclideanLin_iff.mpr hA
  let hb := isSymmetric_toEuclideanLin_iff.mpr hB
  constructor
  · have hh := upper finrank_euclideanSpace _ _ ha hb 0 (fun x => by
      rw [perturbation,zero_mul,add_zero]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
        mul_nonneg (hd j).1 (sq_nonneg _))) i
    rw [add_zero] at hh
    exact hh
  · apply upper finrank_euclideanSpace _ _ hb ha r _ i
    intro x
    rw [perturbation,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    exact add_le_add_right (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hd j).2 (sq_nonneg _)) _

end
end GHUX.Spectral.Weyl
